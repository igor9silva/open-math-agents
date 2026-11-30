// Independently enumerate simultaneous digit patterns by ordered pairs and
// deletion sets. The first implementation searches by branching on an edge.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <string>
#include <vector>

using Mask = unsigned __int128;
using Counts = std::array<uint64_t,5>;
constexpr Mask bit(int p) { return Mask(1) << p; }
int pop(Mask v) { return __builtin_popcountll(uint64_t(v)) + __builtin_popcountll(uint64_t(v >> 64)); }
unsigned position(Mask v) { return uint64_t(v) ? __builtin_ctzll(uint64_t(v)) : 64+__builtin_ctzll(uint64_t(v>>64)); }
std::string str(Mask v) {
    std::string s;
    do { s += char('0' + v % 10); v /= 10; } while (v);
    std::reverse(s.begin(),s.end());
    return s;
}

void choices(const std::vector<Mask>& edges, Mask digits, Mask optional,
             Mask removed, int todo, std::set<Mask>& solutions) {
    if (todo == 0) {
        for (auto e : edges) if (!(removed & e)) return;
        solutions.insert(digits ^ removed);
        return;
    }
    int left = pop(optional);
    while (left-- >= todo) {
        Mask b = optional & -optional;
        optional ^= b;
        choices(edges,digits,optional,removed|b,todo-1,solutions);
    }
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    const int wanted_family = std::stoi(argv[1]), minimum = std::stoi(argv[2]);
    if (minimum < 24 || minimum > 30 || wanted_family < 0 || wanted_family > 2) return 2;
    static std::set<Mask> solutions[32][101];
    static Counts audit[101];
    int family,index,parents=0,cuts=0;
    std::string digits_text;
    while (std::cin >> family >> index >> digits_text) {
        if (family != wanted_family) continue;
        Mask root = 0;
        for (char c : digits_text) root = root * 10 + c-'0';
        int n = pop(root);
        if (n != (family == 0 ? 31 : 30)) return 3;
        ++parents;
        // Choose a point z of the parent that is kept and moves to 0.
        // Its image and all other images are computed as residues directly.
        for (int z = 0; z < 101; ++z) if (root & bit(z)) {
            for (int u = 1; u < 101; ++u) {
                Mask cut = 0;
                for (int x = 0; x < 101; ++x) if (root & bit(x))
                    cut |= bit((u * (101+x-z)) % 101);
                ++cuts;
                for (int m = minimum; m < 101; ++m) {
                    Counts& stats = audit[m];
                    ++stats[0];
                    Mask available = cut & (bit(m)-1);
                    int can_remove = pop(available)-minimum;
                    if (can_remove < 0) { ++stats[1]; continue; }
                    std::vector<Mask> edges;
                    Mask used = 0;
                    int matching = 0;
                    for (Mask aa=available; aa && matching<=can_remove; aa &= aa-1) {
                        int a = position(aa);
                        for (Mask bb=available ^ bit(a); bb; bb &= bb-1) {
                            int b = position(bb);
                            int c = (2*b-a+m) % m;
                            int d = (3*b-2*a+2*m) % m;
                            if (!(available & bit(c)) || !(available & bit(d))) continue;
                            Mask edge = (bit(a)|bit(b)|bit(c)|bit(d)) & ~Mask(1);
                            edges.push_back(edge);
                            if (!(edge & used)) {
                                used |= edge;
                                if (++matching > can_remove) break;
                            }
                        }
                    }
                    if (matching > can_remove) { ++stats[2]; continue; }
                    ++stats[3];
                    std::sort(edges.begin(),edges.end());
                    edges.erase(std::unique(edges.begin(),edges.end()),edges.end());
                    for (int del=matching; del<=can_remove; ++del)
                        choices(edges,available,available ^ Mask(1),0,del,
                                solutions[pop(available)-del][m]);
                }
            }
        }
        std::cerr << "parent " << index << " done\n";
    }
    std::cout << "coverage " << parents << " " << cuts << "\n";
    for (int m=minimum; m<101; ++m) {
        auto stats = audit[m];
        if (stats[0] != stats[1]+stats[2]+stats[3]) return 4;
        std::cout << "checked " << m << " " << stats[0] << " " << stats[1]
                  << " " << stats[2] << " " << stats[3] << "\n";
        for (int target=31; target>=minimum; --target)
            for (Mask s : solutions[target][m])
                std::cout << "solution " << target << " " << m << " " << str(s) << "\n";
    }
}
