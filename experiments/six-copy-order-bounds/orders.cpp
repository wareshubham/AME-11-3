// Input per line: copy count, site count, then the ket-by-bra multiplicities.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

using Counts = std::array<std::array<int, 6>, 6>;

int optimal_exponent(const Counts& edges, int k, int n) {
    const int size = 1 << k;
    int last_ket[6][64]{}, last_bra[6][64]{};
    for (int v = 0; v < k; ++v) {
        for (int mask = 1; mask < size; ++mask) {
            int i = __builtin_ctz(mask);
            int prev = mask & (mask-1);
            last_ket[v][mask] = last_ket[v][prev] + edges[v][i];
            last_bra[v][mask] = last_bra[v][prev] + edges[i][v];
        }
        if (last_ket[v][size-1] != n || last_bra[v][size-1] != n)
            throw std::invalid_argument("incorrect degree");
        for (int mask = 0; mask < size; ++mask) {
            auto& a = last_ket[v][mask];
            auto& b = last_bra[v][mask];
            a = std::min(a, n-a);
            b = std::min(b, n-b);
        }
    }
    int best[64][64]{};
    for (int ket = 0; ket < size; ++ket) {
        for (int bra = 0; bra < size; ++bra) {
            int score = 0;
            for (int m = ket; m; m &= m-1) {
                int v = __builtin_ctz(m);
                score = std::max(score, best[ket ^ (1 << v)][bra] + last_ket[v][bra]);
            }
            for (int m = bra; m; m &= m-1) {
                int v = __builtin_ctz(m);
                score = std::max(score, best[ket][bra ^ (1 << v)] + last_bra[v][ket]);
            }
            best[ket][bra] = score;
        }
    }
    return best[size-1][size-1];
}

int main() {
    int k, sites;
    while (std::cin >> k >> sites) {
        if (k < 1 || k > 6 || sites < 1) return 2;
        Counts edges{};
        for (int a = 0; a < k; ++a)
            for (int b = 0; b < k; ++b)
                if (!(std::cin >> edges[a][b]) || edges[a][b] < 0) return 2;
        std::cout << optimal_exponent(edges, k, sites) << '\n';
    }
    return std::cin.eof() ? 0 : 1;
}
