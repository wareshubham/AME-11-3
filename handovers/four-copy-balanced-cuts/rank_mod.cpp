// Independent rank lower bound from sparse elimination over a checked prime field.
#include <cstdint>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using Key = std::uint64_t;
using Element = std::uint64_t;
using Term = std::pair<Key, Element>;
using Row = std::vector<Term>;

constexpr Element prime = 2147483647;
constexpr auto signed_prime = static_cast<std::int64_t>(prime);

Element normalize(std::int64_t coefficient) {
    auto residue = coefficient % signed_prime;
    return residue < 0 ? residue + signed_prime : residue;
}

Element inverse(Element x) {
    Element value = 1;
    for (Element exponent = prime - 2; exponent; exponent >>= 1) {
        if (exponent & 1) {
            value = value * x % prime;
        }
        x = x * x % prime;
    }
    return value;
}

void reduce(Row& row, const Row& pivot, Row& next) {
    const Element factor = row.back().second;
    next.clear();
    auto a = row.begin();
    auto b = pivot.begin();
    while (a != row.end() || b != pivot.end()) {
        if (b == pivot.end() || (a != row.end() && a->first < b->first)) {
            next.push_back(*a++);
        } else if (a == row.end() || b->first < a->first) {
            next.emplace_back(b->first, prime - factor * b->second % prime);
            ++b;
        } else {
            const Element value = (a->second + prime - factor * b->second % prime) % prime;
            if (value) {
                next.emplace_back(a->first, value);
            }
            ++a;
            ++b;
        }
    }
    row.swap(next);
}

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    try {
        for (Element i = 2; i*i <= prime; ++i) {
            if (prime % i == 0) {
                throw std::logic_error("The modulus must be prime");
            }
        }
        std::unordered_set<Key> omitted{0};
        for (int i = 1; i < argc; ++i) {
            omitted.insert(std::stoull(argv[i]));
        }

        std::unordered_map<Key, Row> pivots;
        std::size_t count = 0;
        std::string line;
        Row row, buffer;
        while (std::getline(std::cin, line)) {
            ++count;
            row.clear();
            std::istringstream input(line);
            Key key;
            std::int64_t coefficient;
            while (input >> key) {
                if (!(input >> coefficient)) {
                    throw std::invalid_argument("Missing sparse row coefficient");
                }
                if (omitted.contains(key)) {
                    continue;
                }
                const auto residue = normalize(coefficient);
                if (residue) {
                    if (!row.empty() && row.back().first >= key) {
                        throw std::invalid_argument("Expected strictly ordered row keys");
                    }
                    row.emplace_back(key, residue);
                }
            }
            if (!input.eof()) {
                throw std::invalid_argument("Malformed sparse row");
            }
            while (!row.empty()) {
                const auto lead = row.back().first;
                const auto found = pivots.find(lead);
                if (found != pivots.end()) {
                    reduce(row, found->second, buffer);
                    continue;
                }
                const Element scale = inverse(row.back().second);
                for (auto& [column, value] : row) {
                    value = value * scale % prime;
                }
                pivots.emplace(lead, std::move(row));
                break;
            }
        }
        std::cout << "{\"prime\":" << prime << ",\"backgrounds\":" << count
                  << ",\"rank\":" << pivots.size() << ",\"omitted_columns\":" << omitted.size() << "}\n";
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
