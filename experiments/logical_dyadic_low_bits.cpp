// Exact split-bitset cover for homogeneous first-order dyadic Weyl conditions.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

namespace {
using Word = std::uint64_t;
using Sign = std::uint32_t;
constexpr int chunk = 13;
constexpr int choices = 1 << chunk;
constexpr int words = choices / 64;
constexpr Sign mask = choices - 1;
constexpr int variables = 2 * chunk;
constexpr int sample_limit = 256;

struct Ray {
    Sign u{};
    Sign v{};
    std::array<std::array<Word, words>, 4> bucket{};

    void populate() {
        for (Sign low = 0; low < choices; ++low) {
            const int code = (std::popcount(low & u) & 1) + 2 * (std::popcount(low & v) & 1);
            bucket[code][low / 64] |= Word{1} << (low % 64);
        }
    }

    const Word* allowed(Sign high) const {
        const Sign lifted = high << chunk;
        const int code = (std::popcount(lifted & u) & 1) + 2 * (std::popcount(lifted & v) & 1);
        return bucket[code].data();
    }
};

struct Summary {
    std::uint64_t count{};
    std::array<Sign, variables> basis{};
    std::vector<Sign> sample;

    void add(Sign low, Sign high) {
        Sign value = low | (high << chunk);
        ++count;
        if (sample.size() < sample_limit) sample.push_back(value << 1);
        while (value) {
            const int bit = std::bit_width(value) - 1;
            if (basis[bit]) value ^= basis[bit];
            else {
                basis[bit] = value;
                break;
            }
        }
    }
};

Summary scan(const std::vector<Ray>& rays, const std::vector<std::vector<int>>& clauses) {
    Summary result;
    std::vector<const Word*> active_rays(rays.size());
    std::array<Word, words> region{};
    std::array<int, words> live{};
    for (Sign high = 0; high < choices; ++high) {
        for (int j = 0; j < static_cast<int>(rays.size()); ++j) active_rays[j] = rays[j].allowed(high);
        region.fill(std::numeric_limits<Word>::max());
        for (int j = 0; j < words; ++j) live[j] = j;
        int count = words;
        for (const auto& clause : clauses) {
            int remaining = 0;
            for (int j = 0; j < count; ++j) {
                const int w = live[j];
                Word united = 0;
                for (int r : clause) united |= active_rays[r][w];
                region[w] &= united;
                if (region[w]) live[remaining++] = w;
            }
            count = remaining;
            if (!count) break;
        }
        for (int j = 0; j < count; ++j) {
            const int w = live[j];
            Word positions = region[w];
            while (positions) {
                const auto bit = std::countr_zero(positions);
                result.add(static_cast<Sign>(64 * w + bit), high);
                positions &= positions - 1;
            }
        }
    }
    return result;
}
}  // namespace

int main() {
    try {
        int representative;
        int orbit_size;
        int n_rays;
        int n_clauses;
        while (std::cin >> representative >> orbit_size >> n_rays >> n_clauses) {
            if (n_rays < 1 || n_rays > 351 || n_clauses < 1 || n_clauses > 729) {
                throw std::runtime_error("Invalid dyadic instance");
            }
            std::vector<Ray> rays(n_rays);
            for (auto& ray : rays) {
                if (!(std::cin >> ray.u >> ray.v) || (ray.u | ray.v) >= (Sign{1} << variables)) {
                    throw std::runtime_error("Invalid homogeneous coefficients");
                }
                ray.populate();
            }
            std::vector<std::vector<int>> clauses;
            for (int j = 0; j < n_clauses; ++j) {
                int size;
                if (!(std::cin >> size) || size < 1 || size > 13) throw std::runtime_error("Invalid clause size");
                std::vector<int> clause(size);
                bool tautological = false;
                for (int& ray : clause) {
                    if (!(std::cin >> ray) || ray < 0 || ray >= n_rays) throw std::runtime_error("Invalid ray index");
                    if (!(rays[ray].u | rays[ray].v)) tautological = true;
                }
                if (!tautological) clauses.push_back(clause);
            }
            const auto summary = scan(rays, clauses);
            if (!summary.count || summary.sample.front() != 0) throw std::runtime_error("Zero mask is missing");
            std::cout << "{\"representative\":" << representative << ",\"orbit_size\":" << orbit_size
                      << ",\"first_order_candidates\":" << summary.count << ",\"span_basis\":[";
            bool first = true;
            for (Sign vector : summary.basis) {
                if (!vector) continue;
                if (!first) std::cout << ',';
                std::cout << (vector << 1);
                first = false;
            }
            std::cout << "],\"sample\":[";
            first = true;
            for (Sign value : summary.sample) {
                if (!first) std::cout << ',';
                std::cout << value;
                first = false;
            }
            std::cout << "]}" << std::endl;
        }
        if (!std::cin.eof()) throw std::runtime_error("Unexpected input termination");
        return 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
