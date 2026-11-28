// Enumerate all possible sets of new points, allowing at most R removals from
// Connor Anderson's 60-point four-progression-free subset of [1,147].
// Build: c++ -std=c++17 -O3 Perfil.cpp -o perfil
// Run:   ./perfil 8                 (one budget)
//        ./perfil 0 1 2 3 4 5 6 7 8 9 10
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using Word = std::uint64_t;
constexpr int N = 147;
constexpr std::array<int, 60> original = {
    1,2,3,6,7,8,10,11,17,21,22,23,25,26,28,32,33,34,36,37,42,48,56,60,61,64,
    66,67,69,73,75,76,78,81,82,83,85,93,101,107,108,111,112,113,115,116,118,
    126,127,128,130,131,136,137,139,140,142,143,144,147};

struct OutsideSet {
    Word lo = 0, hi = 0;
    void toggle(int i) { (i < 64 ? lo : hi) ^= Word{1} << (i % 64); }
    bool in(OutsideSet s) const { return !(lo & ~s.lo) && !(hi & ~s.hi); }
    bool operator==(OutsideSet s) const { return lo == s.lo && hi == s.hi; }
};
struct Hash {
    std::size_t operator()(OutsideSet s) const {
        constexpr Word p = 0x9e3779b97f4a7c15ULL;
        return s.lo ^ ((s.hi + p) * p + (s.lo << 6) + (s.lo >> 2));
    }
};
struct Edge { OutsideSet outside; Word original; };
struct Choice {
    std::vector<int> added;  // indices into Geometry::outsiders, in increasing order
    OutsideSet support;
    Word removed = 0;       // indices into original
};

struct Geometry {
    std::vector<int> outsiders;
    std::vector<std::vector<Edge>> byLast;
    Geometry() {
        std::array<int,N+1> oldIndex{}, newIndex{};
        oldIndex.fill(-1);
        for (int j=0; j<int(original.size()); ++j) oldIndex[original[j]]=j;
        for (int i=1; i<=N; ++i) if (oldIndex[i]<0) {
            newIndex[i]=int(outsiders.size());
            outsiders.push_back(i);
        }
        byLast.resize(outsiders.size());
        for (int d=1; 3*d<N; ++d) for (int a=1; a+3*d<=N; ++a) {
            Edge e{}; int last=-1;
            for (int j=0; j<4; ++j) {
                int value=a+j*d;
                if (oldIndex[value]>=0) e.original |= Word{1} << oldIndex[value];
                else { last=newIndex[value]; e.outside.toggle(last); }
            }
            if (last<0) throw std::logic_error("The supplied seed contains a four-term progression");
            byLast[last].push_back(e);
        }
    }
    std::vector<Word> blockers(const Choice& c) const {
        // Only progressions whose outside points were all inserted survive.
        // Each is visited just once, via its largest outside point.
        std::array<std::vector<Word>,4> bins;
        for (int x:c.added) for (const Edge& e:byLast[x]) if (e.outside.in(c.support))
            bins[__builtin_popcountll(e.original)].push_back(e.original);
        std::vector<Word> edges;
        for (auto& bin:bins) edges.insert(edges.end(),bin.begin(),bin.end());
        return edges;
    }
    bool check(const Choice& c) const {
        std::array<bool,N+1> present{};
        for (int j=0; j<int(original.size()); ++j)
            present[original[j]] = !(c.removed & (Word{1} << j));
        for (int x:c.added) present[outsiders[x]]=true;
        for (int d=1; 3*d<N; ++d) for (int a=1; a+3*d<=N; ++a)
            if (present[a] && present[a+d] && present[a+2*d] && present[a+3*d]) return false;
        return true;
    }
};

// On the first unhit edge every feasible solution must choose one of its old
// vertices. A greedy packing only prunes when disjoint edges exceed the budget.
bool hit(const std::vector<Word>& edges, Word removed, int left, Word& witness) {
    Word used=0, first=0;
    int packed=0;
    for (Word edge:edges) {
        if (edge & removed) continue;
        if (edge==0) return false;
        if (!first) first=edge;
        if (!(edge & used)) {
            used |= edge;
            if (++packed>left) return false;
        }
    }
    if (!first) { witness=removed; return true; }
    for (Word e=first; e; e&=e-1)
        if (hit(edges,removed | (e & -e),left-1,witness)) return true;
    return false;
}

void profile(const Geometry& g, int budget) {
    std::vector<Choice> level(1);
    for (int q=1;; ++q) {
        std::unordered_set<OutsideSet, Hash> previous;
        previous.reserve(level.size());
        for (const Choice& c:level) previous.insert(c.support);
        std::vector<Choice> next;
        for (const Choice& c:level) {
            int begin=c.added.empty()?0:c.added.back()+1;
            for (int x=begin; x<int(g.outsiders.size()); ++x) {
                OutsideSet s=c.support; s.toggle(x);
                // Feasibility is hereditary. Every one-point deletion of the
                // proposed tuple must have survived the preceding level.
                bool possible=true;
                for (int y:c.added) {
                    OutsideSet parent=s; parent.toggle(y);
                    if (!previous.count(parent)) { possible=false; break; }
                }
                if (!possible) continue;
                Choice candidate=c; candidate.added.push_back(x); candidate.support=s;
                if (hit(g.blockers(candidate),0,budget,candidate.removed)) {
                    if (__builtin_popcountll(candidate.removed)>budget || !g.check(candidate))
                        throw std::logic_error("Invalid original-coordinate witness");
                    next.push_back(std::move(candidate));
                }
            }
        }
        std::cout << "r=" << budget << "  q=" << q << "  subsets=" << next.size() << std::endl;
        if (next.empty()) {
            const Choice& example=level.front();
            std::cout << "max=" << q-1 << "  remove";
            for (int j=0; j<int(original.size()); ++j)
                if (example.removed & (Word{1}<<j)) std::cout << ' ' << original[j];
            std::cout << "  add";
            for (int x:example.added) std::cout << ' ' << g.outsiders[x];
            std::cout << '\n';
            if (budget==4) for (const Choice& c:level) {
                std::cout << "triple";
                for (int x:c.added) std::cout << ' ' << g.outsiders[x];
                std::cout << '\n';
            }
            return;
        }
        level=std::move(next);
    }
}

int main(int argc, char** argv) {
    Geometry g;
    if (argc==1) { std::cout << "Usage: perfil R [R ...], e.g. perfil 4 5 8\n"; return 0; }
    for (int i=1; i<argc; ++i) {
        int r=std::stoi(argv[i]);
        if (r<0 || r>int(original.size())) throw std::invalid_argument("Invalid deletion budget");
        profile(g,r);
    }
}
