// Exact exchange distance from the exceptional 28-set, with reversible
// single-site obstructions and disjoint branches for each conflicting edge.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>

namespace {
using W = unsigned __int128;
constexpr int m = 99;
constexpr W bit(int p) { return W(1) << p; }
int pos(W w) { return uint64_t(w) ? __builtin_ctzll(uint64_t(w)) : 64+__builtin_ctzll(uint64_t(w>>64)); }
int size(W w) { return __builtin_popcountll(uint64_t(w)) + __builtin_popcountll(uint64_t(w>>64)); }
std::string digits(W w) {
    std::string s;
    do { s += char('0' + w%10); w/=10; } while (w);
    std::reverse(s.begin(),s.end());
    return s;
}
W rotate(W w,int k) {
    k %= m;
    return (w>>k) | ((w & (bit(k)-1)) << (m-k));
}
W first_edge(W w) {
    for (int d=1;d<=m/2;d++) {
        W z=w & rotate(w,d) & rotate(w,2*d) & rotate(w,3*d);
        if (z) {
            int a=pos(z);
            return bit(a)|bit((a+d)%m)|bit((a+2*d)%m)|bit((a+3*d)%m);
        }
    }
    return 0;
}

struct Ticket { int target; int withdrawn=0; };
struct Exchange {
    W root=0, permitted=0, example=0, normalized=0;
    int maximum=-1, span=m+1, scale=0, origin=0;
    uint64_t ways=0, leaves=0, nodes=0;
    std::vector<int> original;
    std::array<int,m> blocks{};
    std::vector<Ticket> tickets;
    std::array<std::vector<int>,m> affected;

    explicit Exchange(W w):root(w) {
        std::set<W> edges;
        for (int a=0;a<m;a++) for (int d=1;d<m;d++)
            edges.insert(bit(a)|bit((a+d)%m)|bit((a+2*d)%m)|bit((a+3*d)%m));
        for (W e:edges) {
            W missing=e & ~root;
            if (!missing) std::abort();
            if (size(missing)!=1) continue;
            int y=pos(missing), code=tickets.size();
            ++blocks[y];
            tickets.push_back({y,0});
            for (W f=e & root;f;f &= f-1) affected[pos(f)].push_back(code);
        }
        for (int x=0;x<m;x++) {
            if (root & bit(x)) original.push_back(x);
            else if (!blocks[x]) permitted |= bit(x);
        }
    }

    void submit(W w) {
        const int n=size(w);
        if (n<maximum) return;
        if (n>maximum) { maximum=n; ways=0; span=m+1; }
        ++ways;
        for (int u=1;u<m;u++) if (std::gcd(u,m)==1) {
            W scaled=0;
            for (W f=w;f;f &= f-1) scaled |= bit((u*pos(f))%m);
            int first=pos(scaled),prev=first;
            auto gap = [&](int x,int length) {
                int width=m+1-length;
                if (width<span) {
                    span=width; example=w; normalized=rotate(scaled,x);
                    scale=u; origin=x;
                }
            };
            for (W f=scaled & (scaled-1);f;f &= f-1) {
                int x=pos(f); gap(x,x-prev);prev=x;
            }
            gap(first,m+first-prev);
        }
    }

    void cover(W w,W droppable) {
        ++nodes;
        if (size(w)<maximum) return;
        W e=first_edge(w);
        if (!e) { submit(w); return; }
        // Classify by the first deleted point of this particular progression.
        // Earlier points of this edge are compulsory in all subsequent cases.
        for (W f=e & droppable;f;f &= f-1) {
            W b=f & -f;
            droppable &= ~b;
            cover(w ^ b,droppable);
        }
    }

    void omit(int offset,int todo,W base) {
        if (!todo) {
            ++leaves;
            cover(base|permitted,permitted);
            return;
        }
        for (int i=offset;i<=int(original.size())-todo;i++) {
            int x=original[i];
            for (int j:affected[x]) {
                auto& t=tickets[j];
                if (t.withdrawn++ == 0 && --blocks[t.target]==0) permitted |= bit(t.target);
            }
            omit(i+1,todo-1,base ^ bit(x));
            for (int j:affected[x]) {
                auto& t=tickets[j];
                if (--t.withdrawn==0 && blocks[t.target]++==0) permitted &= ~bit(t.target);
            }
        }
    }
};
}

int main(int argc,char** argv) {
    if (argc!=3) return 2;
    int lo=std::stoi(argv[1]),hi=std::stoi(argv[2]);
    if (lo<0 || lo>hi || hi>10) return 2;
    W root=0;
    for (char c:std::string("75607946709985688461963")) root=root*10+c-'0';
    for (int r=lo;r<=hi;r++) {
        Exchange job(root);
        job.omit(0,r,root);
        std::cout << r << ' ' << job.maximum << ' ' << job.ways << ' ' << job.span
                  << ' ' << digits(job.normalized) << ' ' << digits(job.example)
                  << ' ' << job.scale << ' ' << job.origin << ' ' << job.leaves
                  << ' ' << job.nodes << std::endl;
    }
}
