// Smallest integer interval containing eight or nine parallel triples and no four-term progression.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

namespace {
using Word=uint64_t;
bool safe(Word w,int width) {
    for (int d=1;3*d<width;++d) {
        Word two=w & (w>>d);
        if (two & (two>>(2*d))) return false;
    }
    return true;
}
struct Search {
    int width,step,target;
    std::vector<Word> run;
    uint64_t count=0;
    Word example=0;
    uint64_t nodes=0;
    void choose(Word base,Word valid,int have) {
        ++nodes;
        if (have==target) {++count;example=base;return;}
        while (have+__builtin_popcountll(valid)>=target) {
            int x=__builtin_ctzll(valid);
            valid&=valid-1;
            Word a=base|run[x], next=0;
            for (Word test=valid;test;test&=test-1) {
                int y=__builtin_ctzll(test);
                if (safe(a|run[y],width)) next|=Word(1)<<y;
            }
            choose(a,next,have+1);
        }
    }
    void solve() {
        Word first=1 | (Word(1)<<step) | (Word(1)<<(2*step));
        Word possible=0;
        for (int x=0;x+2*step<width;++x) {
            run.push_back(first<<x);
            if (x && safe(first|run[x],width)) possible|=Word(1)<<x;
        }
        choose(first,possible,1);
    }
};
}

int main() {
    for (int k : {8,9}) {
        for (int width=3*k;width<=59;++width) {
            uint64_t total=0;
            for (int s=1;2*s<width;++s) {
                Search search{width,s,k,{}};
                search.solve();
                if ((k==8 && width>=45) || (k==9 && width>=54))
                    std::cerr << k << ' ' << width << ' ' << s << ' ' << search.nodes << '\n';
                if (search.count) std::cout << k << ' ' << width << " step " << s << " count "
                                            << search.count << " point-mask " << search.example << '\n';
                total+=search.count;
            }
            if (total) break;
        }
    }
}
