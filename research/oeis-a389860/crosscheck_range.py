"""Compare the native progression sieve to independently certified Python inverses."""

import argparse
import json
import random
import subprocess
from math import isqrt

from scan import OddInverses, split_twos


def python_roots(inverses, k):
    # Write n = 2^e*u with u odd. For e >= 1 the required odd
    # totient is k / 2^(e-1). These cases are disjoint by valuation.
    twos, _ = split_twos(k)
    roots = list(inverses.roots(k))
    for exponent in range(1, twos + 2):
        required = k >> (exponent - 1)
        roots.extend(u << exponent for u in inverses.roots(required))
    return sorted(roots)[:4]


def trial_primes(bound):
    sieve = bytearray([1]) * (bound + 1)
    for p in range(2, isqrt(bound) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((bound - p*p) // p + 1)
    return [p for p in range(2, bound + 1) if sieve[p]]


def totient(n, primes):
    phi, leftover = n, n
    for p in primes:
        if p * p > leftover:
            break
        if leftover % p == 0:
            phi -= phi // p
            while leftover % p == 0:
                leftover //= p
    if leftover > 1:
        phi -= phi // leftover
    return phi


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable")
    parser.add_argument("limit", type=int)
    parser.add_argument("--sample", type=int, default=2048)
    parser.add_argument("--1296", dest="strengthened", action="store_true")
    args = parser.parse_args()
    residual = 9626953600
    divisor = 1296 if args.strengthened else 432
    rng = random.Random(389860)
    multipliers = args.limit // divisor
    values = {divisor * x for x in rng.sample(range(1, multipliers + 1), min(args.sample, multipliers))}
    values.update(range(residual, args.limit + 1, residual))
    for q in (1, 3, 5, 7, 11, 19, 37, 43):
        k = divisor * q
        while k <= args.limit:
            values.add(k)
            k *= 2
    values.update(range(1, min(200, args.limit) + 1))
    command = [args.executable, str(args.limit), "--values"]
    if args.strengthened:
        command.append("--1296")
    result = subprocess.run(command,
                            input="".join(f"{k}\n" for k in sorted(values)),
                            text=True, capture_output=True, check=True)
    native = {}
    for row in result.stdout.splitlines():
        k, *roots = map(int, row.split())
        if k in native:
            raise ValueError(f"duplicate output row for {k}")
        native[k] = sorted(roots)
    if set(native) != values:
        raise ValueError("missing or unexpected output rows")
    largest = max(x for roots in native.values() for x in roots)
    primes = trial_primes(isqrt(largest))
    inverses = OddInverses(100001)
    witnesses = 0
    fibre_sizes = [0] * 5
    for k, roots in native.items():
        other = python_roots(inverses, k)
        if len(roots) != len(other) or (len(roots) < 4 and roots != other):
            raise ValueError(f"fibre mismatch at {k}: {roots} versus {other}")
        if len(set(roots)) != len(roots) or any(z <= 0 or totient(z, primes) != k for z in roots):
            raise ValueError(f"invalid native witness at {k}: {roots}")
        fibre_sizes[len(roots)] += 1
        witnesses += len(roots)
    print(json.dumps({"inclusive_upper_bound": args.limit, "sampled_divisor": divisor, "random_seed": 389860,
                      "distinct_test_values": len(values), "witnesses_refactored": witnesses,
                      "sample_fibre_sizes_0_1_2_3_at_least_4": fibre_sizes,
                      "mismatches": 0}, indent=2))
