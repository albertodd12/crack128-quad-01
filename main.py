import os
from math import gcd, isqrt

def _primes(B=1000):
    s = bytearray(b"\x01") * (B + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, 32):
        if s[i]:
            s[i*i::i] = b"\x00" * len(s[i*i::i])
    return [i for i in range(2, B + 1) if s[i]]

PRIMES = _primes()
PRIMORIAL = 1
for _p in PRIMES:
    PRIMORIAL *= _p

BASES64 = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)

def is_prime(n):
    if n < 4294967296:
        bases = (2, 7, 61)
    elif n < 2152302898747:
        bases = (2, 3, 5, 7, 11)
    else:
        bases = BASES64
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    nm1 = n - 1
    for a in bases:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == nm1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == nm1:
                break
        else:
            return False
    return True

# work items: [remaining_m, out_list, original_index_key]
# out_list collects prime factors (unsorted); hard queue holds items needing split

def strip(m, out):
    """Remove prime factors <=1000 from m, appending to out. Return cofactor."""
    g = gcd(m, PRIMORIAL)
    if g == 1:
        return m
    for p in PRIMES:
        if p > g:
            break
        if g % p == 0:
            while m % p == 0:
                out.append(p)
                m //= p
            if m == 1:
                return 1
            g //= p
            # g may still contain p powers; loop continues, but recheck
            while g % p == 0:
                g //= p
            if g == 1:
                break
    return m

_prime_cache = {}

def classify(m, out, hard):
    """m has no factor <=1000 (or is a rho piece). Append primes, queue composites."""
    while m > 1:
        r = isqrt(m)
        if r * r == m:
            # factor r twice; r may be composite
            classify(r, out, hard)
            classify(r, out, hard)
            return
        p = _prime_cache.get(m)
        if p is None:
            p = is_prime(m)
            _prime_cache[m] = p
        if p:
            out.append(m)
            return
        hard.append([m, out])
        return

def backtrack(x, ys, n, steps):
    """Solo replay of one Brent block for component n. Return proper factor or None."""
    y = ys
    for _ in range(steps):
        y = (y * y + 2) % n
        g = gcd(x - y, n)
        if g == n:
            return None
        if g > 1:
            return g
    return None

def solo_split(n):
    """Brent rho on one composite; retry with fresh polynomial on failure."""
    c = 1
    while True:
        y = 2
        r = 1
        found = None
        while r <= (1 << 22):
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r:
                ys = y
                block = min(128, r - k)
                q = 1
                for _ in range(block):
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                g = gcd(q, n)
                if g > 1:
                    if g < n:
                        found = g
                    else:
                        yy = ys
                        for _ in range(block):
                            yy = (yy * yy + c) % n
                            gg = gcd(x - yy, n)
                            if 1 < gg < n:
                                found = gg
                                break
                    break
                k += block
            if found:
                return found
            r <<= 1
        c += 1

def packed_brent(items, hard_out):
    """items: list of [m, out] composites (no factor <=1000, not prime/square-checked
    pieces may still be prime). Run packed Brent until every item is split at
    least once; pieces go through classify() into hard_out / out lists.
    Modulus shrinks in place as components resolve, preserving walks."""
    active = items[:]  # list of [m, out]
    N = 1
    for m, _ in active:
        N *= m
    y = 2
    c = 2
    r = 1
    while active:
        x = y
        for _ in range(r):
            y = (y * y + c) % N
        k = 0
        resolved = False
        while k < r and active:
            ys = y
            block = r - k
            if block > 64:
                block = 64
            q = 1
            steps = block
            while steps >= 2:
                y = (y * y + c) % N
                q *= x - y
                y = (y * y + c) % N
                q *= x - y
                q %= N
                steps -= 2
            while steps:
                y = (y * y + c) % N
                q *= x - y
                steps -= 1
            g = gcd(q, N)
            if g > 1:
                # find which components split
                still = []
                for m, out in active:
                    gi = gcd(g, m)
                    if gi == 1:
                        still.append([m, out])
                    elif gi < m:
                        classify(gi, out, hard_out)
                        classify(m // gi, out, hard_out)
                        resolved = True
                    else:
                        # full hit: replay block solo
                        f = backtrack(x % m, ys % m, m, block)
                        if f is None:
                            f = solo_split(m)
                            classify(f, out, hard_out)
                            classify(m // f, out, hard_out)
                        else:
                            classify(f, out, hard_out)
                            classify(m // f, out, hard_out)
                        resolved = True
                if resolved:
                    active = still
                    N = 1
                    for m, _ in active:
                        N *= m
                    if active:
                        y %= N
                        x %= N
                    if not active:
                        break
            k += block
        r <<= 1
        if r > (1 << 22):
            for m, out in active:
                f = solo_split(m)
                classify(f, out, hard_out)
                classify(m // f, out, hard_out)
            return

def solve(nums):
    _prime_cache.clear()
    results = {}
    hard = []
    pending = []  # (x, out)
    for x in nums:
        if x in results:
            continue
        out = []
        results[x] = out
        m = strip(x, out)
        if m > 1:
            pending.append((m, out))
    for m, out in pending:
        classify(m, out, hard)
    # process hard queue in packs of 3, largest first
    while hard:
        hard.sort(key=lambda it: -it[0])
        # take up to 3 with distinct m
        pack = []
        rest = []
        seen = set()
        for it in hard:
            if len(pack) < 4 and it[0] not in seen:
                pack.append(it)
                seen.add(it[0])
            else:
                rest.append(it)
        hard = rest
        packed_brent(pack, hard)
    return [" ".join(map(str, sorted(results[x]))) for x in nums]

def main():
    indir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    outdir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    names = sorted(f for f in os.listdir(indir) if f.endswith(".in"))
    os.makedirs(outdir, exist_ok=True)
    # Clear stale outputs (contents only; /output may be a mounted volume).
    for f in os.listdir(outdir):
        p = os.path.join(outdir, f)
        if os.path.isfile(p):
            os.remove(p)
    for name in names:
        with open(os.path.join(indir, name), "rb") as fh:
            data = fh.read().split()
        nums = list(map(int, data[1:1 + int(data[0])]))
        lines = solve(nums)
        with open(os.path.join(outdir, name[:-3] + ".out"), "w") as fh:
            fh.write("\n".join(lines) + "\n")

if __name__ == "__main__":
    main()
