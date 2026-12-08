// A bit in the mask represents one side partition A of the ket labels.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

struct Mirrors {
    std::vector<std::vector<int>> permutations;
    std::vector<std::vector<std::uint64_t>> sides;
    std::array<std::uint64_t, 7> by_size{};

    explicit Mirrors(int k) {
        std::vector<int> p(k);
        std::iota(p.begin(), p.end(), 0);
        do { permutations.push_back(p); } while (std::next_permutation(p.begin(),p.end()));
        for (int mask=0; mask<(1<<k); ++mask)
            by_size[__builtin_popcount(mask)] |= std::uint64_t(1)<<mask;
        for (const auto& f : permutations) {
            std::vector<int> inv(k);
            for (int i=0; i<k; ++i) inv[f[i]]=i;
            std::vector<std::uint64_t> row;
            for (const auto& site : permutations) {
                std::vector<int> q(k);
                for (int i=0; i<k; ++i) q[i]=inv[site[i]];
                std::uint64_t allowed=0;
                bool involution=true;
                for (int i=0; i<k; ++i) if (q[q[i]]!=i) involution=false;
                if (involution) {
                    for (int mask=0; mask<(1<<k); ++mask) {
                        if (2*__builtin_popcount(mask) < k) continue;
                        bool ok=true;
                        for (int i=0; i<k; ++i)
                            if (q[i]!=i && !(((mask>>i)^(mask>>q[i]))&1)) ok=false;
                        if (ok) allowed |= std::uint64_t(1)<<mask;
                    }
                }
                row.push_back(allowed);
            }
            sides.push_back(std::move(row));
        }
    }
};

int main() {
    std::vector<Mirrors> data;
    for (int k=0; k<=6; ++k) data.emplace_back(k);
    int k,n;
    while (std::cin >> k >> n) {
        if (k<1 || k>6 || n<1) return 2;
        std::vector<int> sites(n);
        const auto& tab=data[k];
        for (auto& x : sites)
            if (!(std::cin>>x) || x<0 || x>=int(tab.permutations.size())) return 2;
        int best=k+1, choice=-1, side=0;
        for (int f=0; f<int(tab.sides.size()); ++f) {
            auto allowed=tab.sides[f][sites.front()];
            for (int p : sites) {
                if (!allowed) break;
                allowed &= tab.sides[f][p];
            }
            for (int a=(k+1)/2; allowed && a<best; ++a) {
                auto cand=allowed & tab.by_size[a];
                if (cand) {
                    best=a; choice=f; side=__builtin_ctzll(cand);
                    break;
                }
            }
            if (best==(k+1)/2) break;
        }
        std::cout<<choice<<' '<<side<<'\n';
    }
    return std::cin.eof()?0:1;
}
