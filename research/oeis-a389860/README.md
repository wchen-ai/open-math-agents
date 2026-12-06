# A389860 proof and computation

For a positive integer k, take all positive solutions of φ(x) = k. The question is whether a set of exactly one, two, or three solutions can have integer mean.

**For every k ≤ 10²⁰³, a fibre with exactly one, two or three positive preimages has nonintegral mean.** Any counterexample at a larger k requires 1,048,576 to divide k. The Lean theorem `A389860.no_integral_mean_through` proves both the bounded range and the divisibility condition using finite lists of prime squares. [Direct Lean proof](A389860Bound.lean).

- For one or two preimages, the exceptional case requires 2³⁹ ∣ k. Throughout the bounded range a nonempty fibre with at most two elements consists of x and 2x for some odd x. Its mean is 3x/2. [One- and two-member proof](https://github.com/lefttosolve2/open-math-agents/pull/211398).
- For three preimages and an integral mean, either 2⁴⁰ ∣ k or 2²⁰·3¹⁴ ∣ k. If all members are even, each is a multiple of 36 and 2²⁴·3¹⁵ ∣ k. The proof uses the smallest member and three disjoint lists of primes. If the fibre contains an odd x, its members are x, 2x and a multiple of four. The proof treats the third member according to its powers of two and three. [Mixed triples](https://github.com/lefttosolve2/open-math-agents/pull/211516) and [even triples](https://github.com/lefttosolve2/open-math-agents/pull/211913).
- `A389860.integral_mean_bound` gives the common necessary conditions. `A389860.three_integral_obstruction` gives the stronger alternative for triples. The unrestricted conjecture remains open.

The theorem `A389860.selected_prime_values` rules out all three cardinalities at integer mean for every k = 2ᵃ3ᵇpᶜ with p in {5, 7, 13, 19, 37, 109, 163}. The exponents are arbitrary nonnegative integers. On multiples of 1296 in these families the proof constructs four distinct preimages. For example, the four integers 972, 978, 1026 and 1134 each have totient 324.

Two further constructions give at least four preimages for the following values.

- 24 · 2ᵃ · 3ᵇ · φ(m) for every positive m coprime to 2730. Multiply the four seeds 72, 78, 84 and 90 by m · 2ᵃ · 3ᵇ.
- 24 · 2ᵃ · 3ᵇ · (p−1) · pᶜ for every prime p > 3. Additional seed sets handle 5, 7 and 13.

## Reproduce the Lean check

Use the Lean and Mathlib versions pinned by the repository's formal-conjectures checkout. With `OMA_FC` set to that checkout and its Mathlib cache installed, run the following in this repository. The checker stages the original statement and each required reduction in a temporary directory and audits the final theorems.

```sh
repo_root=$(pwd)
(cd "$OMA_FC" && lake env python3 "$repo_root/research/oeis-a389860/check_result.py" --bound-only)
```

Omit `--bound-only` to rebuild the earlier results and the computational recurrence as well.

## Reproduce the finite computation

```sh
cd research/oeis-a389860
c++ -std=c++17 -O3 verify_range.cpp -o verify_range
./verify_range 1000000000000 --1296
python3 crosscheck_range.py ./verify_range 1000000000000 --1296
```

For an odd prime p in a preimage, p−1 divides k. The C++ program enumerates the eligible primes and all compatible exponents in a fixed order. At each successive power of two it obtains the even preimages by doubling the odd solutions at that level and the even solutions at the preceding level. The prime-divisor condition and the even-preimage recurrence are proved in Lean by `candidate_prime_divisor` and `even_preimage_step`. Four distinct witnesses suffice to discard a value. Fibres with at most three members are fully enumerated and their sums are checked modulo their cardinalities.

The Python checker uses a separate factorization and primality implementation, and enumerates the possible exponents of two directly. A fixed sample includes 2,567 values and 9,435 recomputed totients. Both programs also compare small fibres against a direct totient sieve.

## Counts through one trillion

The inclusive range 1 ≤ k ≤ 10¹² contains 771,604,938 multiples of 1296. The other k are covered by the Lean theorem. The entire range contains no instance with one, two, or three positive preimages and integer mean.

| Number of positive preimages | Multiples of 1296 in the range |
| --- | ---: |
| 0 | 15,532,774 |
| 1 | 0 |
| 2 | 6,083,939 |
| 3 | 2,740,608 |
| At least 4 | 747,247,617 |

The finite counts come from the C++ computation. The two- and three-member fibres were checked using their complete sums.
