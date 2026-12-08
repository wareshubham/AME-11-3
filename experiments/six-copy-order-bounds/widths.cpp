// Independent order audit by minimizing total variation of the cut size.
// Input: k, number of sites, and one lexicographic permutation index per site.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <vector>

int main() {
    int k, n;
    std::array<std::vector<std::vector<int>>, 7> permutations;
    while (std::cin >> k >> n) {
        if (k < 1 || k > 6 || n != 11) return 2;
        auto& table = permutations[k];
        if (table.empty()) {
            std::vector<int> p(k);
            std::iota(p.begin(), p.end(), 0);
            do { table.push_back(p); } while (std::next_permutation(p.begin(), p.end()));
        }
        // adj[v][s] counts edges from v to the opposite-side subset s.
        int adj[12][64]{};
        for (int site = 0; site < n; ++site) {
            int index;
            if (!(std::cin >> index) || index < 0 || index >= int(table.size())) return 2;
            for (int a = 0; a < k; ++a) {
                int b = table[index][a];
                ++adj[a][1<<b];
                ++adj[b+k][1<<a];
            }
        }
        for (int v = 0; v < 2*k; ++v)
            for (int s = 1; s < (1<<k); ++s)
                if (s & (s-1))
                    adj[v][s] = adj[v][s & (s-1)] + adj[v][s & -s];

        std::array<int,4096> width{}, variation{};
        const int half = 1 << k;
        for (int mask = 1; mask < half*half; ++mask) {
            int v = __builtin_ctz(mask);
            int opposite = v < k ? mask >> k : mask & (half-1);
            width[mask] = width[mask & (mask-1)] + n - 2*adj[v][opposite];
            int least = 2*k*n;
            for (int m = mask; m; m &= m-1) {
                int prev = mask ^ (m & -m);
                least = std::min(least, variation[prev] + std::abs(width[prev]-width[mask]));
            }
            variation[mask] = least;
        }
        int total = variation[half*half-1];
        if (width[half*half-1] || total%2) return 3;
        std::cout << k*n - total/2 << '\n';
    }
    return std::cin.eof() ? 0 : 1;
}
