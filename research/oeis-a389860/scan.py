"""Look for one-, two- or three-solution totient fibres with integral mean."""

import argparse
import json
from functools import lru_cache
from math import gcd, isqrt


def split_twos(n):
    exponent = (n & -n).bit_length() - 1
    return exponent, n >> exponent


class OddInverses:
    def __init__(self, max_odd):
        self.spf = [0] * (max_odd + 1)
        for p in range(3, isqrt(max_odd) + 1, 2):
            if not self.spf[p]:
                for n in range(p * p, max_odd + 1, 2 * p):
                    if not self.spf[n]:
                        self.spf[n] = p

    @lru_cache(maxsize=16384)
    def factors(self, n):
        factors = []
        # Individual cross-checks can involve odd parts beyond the dense
        # search's sieve. Trial division keeps those factorizations exact.
        trial = 3
        while n >= len(self.spf) and trial * trial <= n:
            if n % trial == 0:
                e = 0
                while n % trial == 0:
                    n //= trial
                    e += 1
                factors.append((trial, e))
            trial += 2
        if n >= len(self.spf):
            factors.append((n, 1))
            return tuple(factors)
        while n > 1:
            p = self.spf[n] or n
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            factors.append((p, e))
        return tuple(factors)

    @lru_cache(maxsize=16384)
    def divisors(self, n):
        ds = [1]
        for p, exponent in self.factors(n):
            ds = [d * p**e for d in ds for e in range(exponent + 1)]
        return tuple(ds)

    @lru_cache(maxsize=131072)
    def prime(self, p):
        for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            if p % q == 0:
                return p == q
        twos, odd = split_twos(p - 1)
        # A failing strong probable-prime test certifies compositeness.
        for a in (2, 3, 5):
            x = pow(a, odd, p)
            if x in (1, p - 1):
                continue
            for _ in range(twos - 1):
                x = x * x % p
                if x == p - 1:
                    break
            else:
                return False
        # Certify primality using every prime divisor of p-1. Under these
        # conditions each prime dividing p must itself be 1 modulo p-1.
        needed = {2} | {q for q, _ in self.factors(odd)}
        for a in range(2, p):
            if pow(a, p - 1, p) != 1:
                return False
            needed = {q for q in needed if gcd(pow(a, (p - 1) // q, p) - 1, p) != 1}
            if not needed:
                return True
        return False

    @lru_cache(maxsize=8192)
    def candidates(self, k):
        twos, odd = split_twos(k)
        return tuple(p for d in self.divisors(odd) for j in range(1, twos + 1)
                     if self.prime(p := (d << j) + 1))

    @lru_cache(maxsize=16384)
    def roots(self, k, lower=2):
        """Return every odd preimage if fewer than four, otherwise four witnesses."""
        if k == 1:
            return (1,)
        roots = []
        for p in self.candidates(k):
            if p <= lower:
                continue
            power, phi = p, p - 1
            while k % phi == 0:
                for r in self.roots(k // phi, p):
                    roots.append(r * power)
                    if len(roots) == 4:
                        return tuple(roots)
                phi *= p
                power *= p
        return tuple(roots)


def check_against_sieve(inverses, limit=200):
    # For every positive n, n <= 2*phi(n)^2. This follows on prime powers
    # by multiplication, with the factor 2 needed only for 2 to the first power.
    end = 2 * limit**2
    phi = list(range(end + 1))
    for p in range(2, end + 1):
        if phi[p] == p:
            for n in range(p, end + 1, p):
                phi[n] -= phi[n] // p
    expected = [[] for _ in range(limit + 1)]
    for n in range(1, end + 1):
        if phi[n] <= limit:
            expected[phi[n]].append(n)
    for k in range(1, limit + 1):
        got = set(inverses.roots(k))
        odds = [n for n in expected[k] if n % 2]
        assert len(got) == min(4, len(odds)) and got.issubset(odds)
    for odd in range(1, limit + 1, 2):
        even = []
        k = odd
        while k <= limit:
            odds = inverses.roots(k)
            even = [2 * n for n in (*odds, *even)]
            witnesses = set(odds).union(even)
            if len(witnesses) < 4:
                assert witnesses == set(expected[k])
            else:
                assert witnesses.issubset(expected[k])
            k *= 2


def scan(max_odd, max_twos):
    inv = OddInverses(max(max_odd, 201))
    check_against_sieve(inv)
    counts = [0] * 5
    tail = 0
    high = 0
    hits = []
    for odd in range(1, max_odd + 1, 2):
        even_roots = []
        for j in range(max_twos + 1):
            k = odd << j
            odds = inv.roots(k)
            # Even roots either double an odd root at k or double an even
            # root at k/2. These two sets are disjoint.
            even_roots = [2 * z for z in odds] + [2 * z for z in even_roots]
            size = len(odds) + len(even_roots)
            counts[min(size, 4)] += 1
            if 1 <= size <= 3:
                high += k > 200_000_000
                roots = sorted([*odds, *even_roots])
                if sum(roots) % size == 0:
                    hits.append({"k": k, "roots": roots})
            if len(even_roots) >= 4:
                # Doubling these four distinct even roots preserves the
                # lower bound at every higher level for this odd part.
                tail += max_twos - j
                counts[4] += max_twos - j
                break
    total = ((max_odd + 1) // 2) * (max_twos + 1)
    assert sum(counts) == total
    return {"max_odd_part": max_odd, "max_twos": max_twos, "k_values": total,
            "fibre_sizes_0_1_2_3_at_least_4": counts, "covered_by_doubling": tail,
            "small_nonempty_fibres_above_200_million": high, "counterexamples": hits}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-odd", type=int, required=True)
    parser.add_argument("--max-twos", type=int, required=True)
    args = parser.parse_args()
    if args.max_odd < 1 or args.max_twos < 0:
        parser.error("Use a positive odd-part bound and a nonnegative exponent bound.")
    print(json.dumps(scan(args.max_odd, args.max_twos), indent=2))
