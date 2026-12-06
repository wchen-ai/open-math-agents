// Exhaustively check the remaining multiples of 1296 below 10^202
// from A389860Result.lean. Legacy mode covers multiples of 432 or 9626953600.
// Build with c++ -std=c++17 -O3 verify_range.cpp -o verify_range.
// Run ./verify_range 1000000000000 --1296 for the strengthened bound.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <functional>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
constexpr U initial_divisor = 432;
constexpr U strengthened_divisor = 1296;
constexpr U second_divisor = 9626953600;

U multiply(U a, U b) {
    if (b && a > std::numeric_limits<U>::max() / b)
        throw std::overflow_error("preimage overflow");
    return a * b;
}

U integer_sqrt(U n) {
    U r = static_cast<U>(std::sqrt(static_cast<long double>(n)));
    while (r + 1 <= n / (r + 1)) ++r;
    while (r && r > n / r) --r;
    return r;
}

struct Witnesses {
    std::array<U, 4> values{};
    unsigned size = 0;

    void add(U n) {
        if (size < values.size()) values[size++] = n;
    }
};

class Inverses {
    static constexpr U tile_size = 24576; // A multiple of 64 and all residue periods.
    static constexpr U absent = std::numeric_limits<U>::max();
    struct Run { U first, last, offset; };
    struct Progression {
        U step, period, width;
        std::array<unsigned, 6> slot{};
        std::vector<U> composite;
    };
    U limit, divisor, quotient, packed_size = 0;
    std::vector<U> tile_offset;
    std::vector<Run> runs;
    std::vector<unsigned> primes;
    std::vector<std::uint16_t> odd_factor;
    std::vector<unsigned> group;
    std::vector<Progression> sieves;

    void prepare_tiles(U low, U high) {
        // For m in [low,high], every divisor u=m/e lies between ceil(low/e)
        // and floor(high/e). For e>sqrt(high), all such u are already small.
        std::vector<int> changes(high / tile_size + 3);
        auto include = [&](U a, U b) {
            if (a > b) return;
            ++changes[a / tile_size];
            --changes[b / tile_size + 1];
        };
        U root = integer_sqrt(high);
        include(0, root);
        for (U e = 1; e <= root; ++e) include((low + e - 1) / e, high / e);
        tile_offset.assign(high / tile_size + 1, absent);
        int active = 0;
        for (U i = 0; i < tile_offset.size(); ++i) {
            active += changes[i];
            if (!active) continue;
            U first = i * tile_size, last = std::min(high, first + tile_size - 1);
            if (runs.empty() || runs.back().last + 1 != first) runs.push_back({first,last,packed_size});
            else runs.back().last = last;
            tile_offset[i] = packed_size;
            packed_size += tile_size;
        }
    }

    U packed(U u) const {
        U t = u / tile_size;
        if (t >= tile_offset.size() || tile_offset[t] == absent) return absent;
        return tile_offset[t] + u % tile_size;
    }

    void prepare_primes() {
        U bound = integer_sqrt(limit + 1);
        std::vector<bool> composite(bound + 1);
        for (U p = 2; p <= bound; ++p) {
            if (composite[p]) continue;
            primes.push_back(static_cast<unsigned>(p));
            for (U n = p * p; n <= bound; n += p) composite[n] = true;
        }
        odd_factor.resize(packed_size / 2 + 1);
        for (const auto& run : runs) {
            for (U p : primes) {
                if (p * p > run.last) break;
                if (p == 2) continue;
                U start = std::max(p*p, ((run.first+p-1)/p)*p);
                if (!(start & 1)) start += p;
                for (U n = start; n <= run.last; n += 2*p) {
                    auto& item = odd_factor[(run.offset + n - run.first) / 2];
                    if (!item) item = static_cast<std::uint16_t>(p);
                }
            }
        }
        // For p-1 dividing divisor*m, u=(p-1)/gcd(p-1,divisor) divides m.
        // In the progression g*u+1 only u coprime to divisor/g can have this
        // canonical representation. Both supported divisors have primes 2,3.
        for (U g = 2; g <= divisor; g += 2) {
            if (divisor % g) continue;
            for (U r = 0; r < divisor; r += 2)
                if (std::gcd(r, divisor) == g) group[r] = static_cast<unsigned>(sieves.size());
            U left = divisor / g;
            U period = (left % 2 == 0 ? 2 : 1) * (left % 3 == 0 ? 3 : 1);
            sieves.push_back({g, period, 0, {}, {}});
            auto& sieve = sieves.back();
            for (U r = 0; r < period; ++r)
                if (std::gcd(r, period) == 1) sieve.slot[r] = static_cast<unsigned>(sieve.width++);
            sieve.composite.resize(((packed_size / period + 1) * sieve.width) / 64 + 1);
            std::vector<U> inverse(g);
            for (U r = 1; r < g; ++r) {
                if (std::gcd(r, g) != 1) continue;
                U v = 1;
                while ((r*v) % g != 1) ++v;
                inverse[r] = v;
            }
            for (const auto& run : runs) {
                for (U p : primes) {
                    if (p * p > g * run.last + 1) break;
                    if (g % p == 0) continue;
                    // Solve g*u+1 = p*v in the initial residue class modulo p.
                    U start = (p * inverse[p % g] - 1) / g;
                    U from = std::max(run.first, (p*p - 1 + g - 1) / g);
                    if (start < from) start += ((from - start + p - 1) / p) * p;
                    U common = std::gcd(period, p);
                    U stride = (p / common) * period, bits = (p / common) * sieve.width;
                    for (U r = 0; r < period; ++r) {
                        if (std::gcd(r, period) != 1 || r % common != start % common) continue;
                        U u = start;
                        while (u % period != r) u += p;
                        if (u > run.last) continue;
                        U index = ((run.offset + u - run.first) / period) * sieve.width + sieve.slot[r];
                        U end = index + ((run.last - u) / stride) * bits;
                        for (; index <= end; index += bits)
                            sieve.composite[index / 64] |= U(1) << (index % 64);
                    }
                }
            }
        }
    }

    bool prime(U p) const {
        if (p < 3 || !(p & 1)) return p == 2;
        if (p > limit + 1) throw std::logic_error("primality bound");
        const auto& sieve = sieves[group[(p - 1) % divisor]];
        U u = (p - 1) / sieve.step;
        U position = packed(u);
        if (position != absent && u <= runs.back().last) {
            U index = (position / sieve.period) * sieve.width + sieve.slot[u % sieve.period];
            return !(sieve.composite[index / 64] & (U(1) << (index % 64)));
        }
        for (U q : primes) {
            if (q * q > p) break;
            if (p % q == 0) return false;
        }
        return true;
    }

    std::vector<U> divisors(U odd) const {
        std::vector<U> result{1};
        auto remove = [&](U p) {
            auto before = result.size();
            U power = 1;
            do {
                odd /= p;
                power *= p;
                for (std::size_t i = 0; i < before; ++i) result.push_back(result[i] * power);
            } while (odd % p == 0);
        };
        if (odd % 3 == 0) remove(3);
        auto stored = [&](U n) { return n <= runs.back().last && packed(n) != absent; };
        if (!stored(odd) && prime(odd)) remove(odd);
        if (!stored(odd)) {
            for (U p : primes) {
                if (p * p > odd || stored(odd)) break;
                if (odd % p == 0) {
                    remove(p);
                    if (!stored(odd) && prime(odd)) remove(odd);
                }
            }
            if (!stored(odd)) remove(odd);
        }
        while (odd > 1) {
            U position = packed(odd);
            if (position == absent || odd > runs.back().last) {
                // Used only by arbitrary --values queries outside the slab.
                U factor = 0;
                for (U p : primes) {
                    if (p*p > odd) break;
                    if (odd % p == 0) { factor = p; break; }
                }
                remove(factor ? factor : odd);
                continue;
            }
            U p = odd_factor[position / 2];
            remove(p ? p : odd);
        }
        return result;
    }

    static void odd_roots(U k, const std::vector<U>& candidates, std::size_t first,
                          U product, Witnesses& out) {
        if (k == 1) {
            out.add(product);
            return;
        }
        if (k & 1) return;
        for (std::size_t i = first; i < candidates.size() && out.size < 4; ++i) {
            U p = candidates[i];
            if (p - 1 > k || k % (p - 1)) continue;
            U left = k / (p - 1), current = multiply(product, p);
            while (true) {
                // Enumerating primes in decreasing order gives each odd
                // factorization once. Each further copy of p costs p in phi.
                odd_roots(left, candidates, i + 1, current, out);
                if (out.size == 4 || left % p) break;
                left /= p;
                current = multiply(current, p);
            }
        }
    }

public:
    Inverses(U maximum, U step, U low, U high) : limit(maximum), divisor(step),
        quotient(maximum / step), group(step) {
        if (!low || low > high || high > quotient) throw std::invalid_argument("invalid multiplier slab");
        prepare_tiles(low, high);
        prepare_primes();
    }

    // The last argument counts consecutive levels already certified to have
    // four even witnesses. The individual witnesses are for the first level.
    template<class Report>
    void levels(U odd, unsigned low, unsigned high, Report report) const {
        std::vector<U> candidates;
        for (U d : divisors(odd)) {
            for (unsigned j = 1; j <= high; ++j) {
                U p = (d << j) + 1;
                if (prime(p)) candidates.push_back(p);
            }
        }
        std::sort(candidates.begin(), candidates.end(), std::greater<U>());
        Witnesses previous_even;
        for (unsigned j = 0; j <= high; ++j) {
            U k = odd << j;
            Witnesses odds, even;
            if (previous_even.size < 4) odd_roots(k, candidates, 0, 1, odds);
            for (unsigned i = 0; i < odds.size; ++i) even.add(multiply(2, odds.values[i]));
            for (unsigned i = 0; i < previous_even.size; ++i)
                even.add(multiply(2, previous_even.values[i]));
            if (j >= low) {
                if (even.size == 4) {
                    report(k, even, high - j + 1);
                    return;
                }
                Witnesses all = odds;
                for (unsigned i = 0; i < even.size; ++i) all.add(even.values[i]);
                report(k, all, 1);
            }
            previous_even = even;
        }
    }
};

void crosscheck(const Inverses& inverses) {
    constexpr unsigned bound = 200;
    // n <= 2*phi(n)^2 follows prime-power by prime-power. Hence this direct
    // sieve lists the complete fibres at the small values used for comparison.
    std::vector<unsigned> phi(2 * bound * bound + 1);
    std::iota(phi.begin(), phi.end(), 0);
    for (unsigned p = 2; p < phi.size(); ++p)
        if (phi[p] == p)
            for (unsigned n = p; n < phi.size(); n += p) phi[n] -= phi[n] / p;
    std::array<std::vector<U>, bound + 1> expected;
    for (unsigned n = 1; n < phi.size(); ++n)
        if (phi[n] <= bound) expected[phi[n]].push_back(n);
    for (unsigned k = 1; k <= bound; ++k) {
        unsigned j = 0;
        while ((k >> j) % 2 == 0) ++j;
        inverses.levels(k >> j, j, j, [&](U value, Witnesses w, unsigned run) {
            if (value != k || run != 1 || w.size != std::min<std::size_t>(4, expected[k].size()))
                throw std::logic_error("small-fibre cardinality");
            std::sort(w.values.begin(), w.values.begin() + w.size);
            for (unsigned i = 0; i < w.size; ++i)
                if ((i && w.values[i - 1] == w.values[i]) ||
                    !std::binary_search(expected[k].begin(), expected[k].end(), w.values[i]))
                    throw std::logic_error("small-fibre witness");
        });
    }
}

int main(int argc, char** argv) {
    if (argc < 2 || argc > 5)
        throw std::invalid_argument("expected an inclusive upper bound and optional --1296 or --values");
    bool values = false, strengthened = false;
    U block = 16000000;
    for (int i = 2; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--values") values = true;
        else if (arg == "--1296") strengthened = true;
        else if (arg.rfind("--block=", 0) == 0) block = std::stoull(arg.substr(8));
        else throw std::invalid_argument("unknown option");
    }
    U limit = std::stoull(argv[1]);
    U divisor = strengthened ? strengthened_divisor : initial_divisor;
    U maximum = strengthened ? 1000000000000ULL : 100000000000ULL;
    if (limit < divisor || limit > maximum || block == 0 || block > 16000000)
        throw std::invalid_argument("bound or block size outside supported range");
    U quotient = limit / divisor;
    if (values) {
        Inverses inverses(limit, divisor, 1, std::min<U>(quotient, 2000000));
        crosscheck(inverses);
        U k;
        while (std::cin >> k) {
            if (!k || k > limit) throw std::invalid_argument("value outside checked range");
            unsigned j = 0;
            while ((k >> j) % 2 == 0) ++j;
            inverses.levels(k >> j, j, j, [&](U value, Witnesses w, unsigned) {
                std::cout << value;
                for (unsigned i = 0; i < w.size; ++i) std::cout << ' ' << w.values[i];
                std::cout << '\n';
            });
        }
        return 0;
    }
    std::array<U, 5> counts{};
    std::vector<std::pair<U, Witnesses>> hits;
    auto record = [&](U k, Witnesses w, unsigned run) {
        counts[w.size] += run;
        if (w.size && w.size < 4) {
            U remainder = 0;
            for (unsigned i = 0; i < w.size; ++i) remainder += w.values[i] % w.size;
            if (remainder % w.size == 0) hits.emplace_back(k, w);
        }
    };
    for (U begin = 1; begin <= quotient; begin += block) {
        U end = std::min(quotient, begin + block - 1);
        Inverses inverses(limit, divisor, begin, end);
        if (begin == 1) crosscheck(inverses);
        // Each m in this slab lies on exactly one chain with a fixed odd part.
        // Its maximal member in the slab has 2*m > end.
        for (U m = std::max(begin, end / 2 + 1); m <= end; ++m) {
            unsigned hi = 0;
            while (((m >> hi) & 1) == 0) ++hi;
            unsigned lo = hi;
            U first = m;
            while (lo && first / 2 >= begin) { --lo; first /= 2; }
            inverses.levels((divisor / 16) * (m >> hi), 4 + lo, 4 + hi, record);
        }
        if (quotient > block) std::cerr << "Checked progression through " << end * divisor << '\n';
    }
    for (U k = second_divisor; !strengthened && k <= limit; k += second_divisor) {
        if (k % divisor == 0) continue;
        Inverses inverses(limit, divisor, 1, std::min<U>(quotient, 2000000));
        unsigned j = 0;
        while ((k >> j) % 2 == 0) ++j;
        inverses.levels(k >> j, j, j, record);
    }
    U total = std::accumulate(counts.begin(), counts.end(), U(0));
    U expected = limit / divisor;
    if (!strengthened) expected += limit / second_divisor - limit / std::lcm(divisor, second_divisor);
    if (total != expected) throw std::logic_error("candidate coverage");
    std::cout << "{\n  \"inclusive_upper_bound\": " << limit << ",\n  \"required_divisors\": [" << divisor;
    if (!strengthened) std::cout << ", " << second_divisor;
    std::cout << "],\n  \"candidate_values\": " << total << ",\n  \"fibre_sizes_0_1_2_3_at_least_4\": [";
    for (unsigned i = 0; i < counts.size(); ++i) std::cout << (i ? ", " : "") << counts[i];
    std::cout << "],\n  \"counterexamples\": [";
    for (std::size_t i = 0; i < hits.size(); ++i) {
        const auto& [k, w] = hits[i];
        std::cout << (i ? ", " : "") << "{\"k\": " << k << ", \"roots\": [";
        for (unsigned j = 0; j < w.size; ++j) std::cout << (j ? ", " : "") << w.values[j];
        std::cout << "]}";
    }
    std::cout << "]\n}\n";
}
