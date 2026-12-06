# A389860 proof and computation

For a positive integer k, take all positive solutions of φ(x) = k. The question is whether a set of exactly one, two, or three solutions can have integer mean.

For **every k ≤ 10²⁰²**, any counterexample must have exactly three preimages, and 1296 must divide k. The same conclusion holds for any k with 2³⁹ ∤ k. The theorem `A389860.bounded_cardinality` combines the checked reductions. In this range a nonempty fibre with at most two positive preimages is {x, 2x} with x odd, so its mean is 3x/2.

For **every k ≤ 2·10²⁰²**, if a three-member fibre has integral mean and contains an odd x, its members are x, 2x and y with **y ≡ 108 (mod 216)**. This conclusion also holds at any k with 2²¹ ∤ k. The theorem is `A389860.bounded_mixed_triple`. When all three members are even, the earlier theorem `all_nine` forces each to be a multiple of 36.

The theorem `A389860.selected_prime_values` rules out all three cardinalities at integer mean for every k = 2ᵃ3ᵇpᶜ with p in {5, 7, 13, 19, 37, 109, 163}. The exponents are arbitrary nonnegative integers. On multiples of 1296 in these families the proof constructs four distinct preimages. For example, the four integers 972, 978, 1026 and 1134 each have totient 324.

Two further constructions give at least four preimages for the following values.

- 24 · 2ᵃ · 3ᵇ · φ(m) for every positive m coprime to 2730. Multiply the four seeds 72, 78, 84 and 90 by m · 2ᵃ · 3ᵇ.
- 24 · 2ᵃ · 3ᵇ · (p−1) · pᶜ for every prime p > 3. Additional seed sets handle 5, 7 and 13.

## Reproduce the Lean check

Use the Lean and Mathlib versions pinned by the repository's formal-conjectures checkout. With `OMA_FC` set to that checkout and its Mathlib cache installed, run the following in this repository. Historical statements are staged in a temporary directory. The final axiom audit checks each reported theorem.

```sh
repo_root=$(pwd)
(cd "$OMA_FC" && lake env python3 "$repo_root/research/oeis-a389860/check_result.py")
```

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
