// Complete each eight- or nine-start pattern by adding every individually feasible site.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int N=101;
using Set=unsigned __int128;
constexpr Set full=(Set(1)<<N)-1;
Set bit(int x) {return Set(1)<<x;}
Set read(const std::string& digits) {Set w=0;for (char c:digits) w=10*w+c-'0';return w;}
std::string decimal(Set w) {
    if (w<10) return std::to_string(static_cast<unsigned>(w));
    return decimal(w/10)+static_cast<char>('0'+w%10);
}
int size(Set w) {return __builtin_popcountll(w)+__builtin_popcountll(w>>64);}
int first(Set w) {
    uint64_t low=w;
    return low?__builtin_ctzll(low):64+__builtin_ctzll(static_cast<uint64_t>(w>>64));
}
Set shift(Set w,int d) {return ((w << d)&full) | (w >> (N-d));}
std::vector<Set> through[N];
bool canAdd(Set base,int x) {
    for (Set others:through[x]) if ((others & base)==others) return false;
    return true;
}
std::map<std::pair<int,int>,uint64_t> counts;
std::map<std::pair<int,int>,Set> examples;
int maxExtras=0;
void extend(Set original,int k,Set occupied,Set candidates) {
    Set starts=occupied & shift(occupied,N-1) & shift(occupied,N-2);
    if (starts==original) {
        auto key=std::make_pair(k,size(occupied));
        ++counts[key];examples[key]=occupied;
    }
    while (candidates) {
        int x=first(candidates);
        candidates&=candidates-1;
        if (canAdd(occupied,x)) extend(original,k,occupied|bit(x),candidates);
    }
}
}

int main(int argc,char **argv) {
    if (argc!=2) return 2;
    for (int a=0;a<N;++a) for (int d=1;d<=50;++d) {
        Set edge=0;
        for (int i=0;i<4;++i) edge|=bit((a+i*d)%N);
        for (Set scan=edge;scan;scan&=scan-1) {
            int x=first(scan);through[x].push_back(edge ^ bit(x));
        }
    }
    std::ifstream input(argv[1]);
    int k;std::string word;
    while (input >> k >> word) {
        Set t=read(word);
        if (size(t)!=k || (k!=8 && k!=9)) throw std::runtime_error("invalid input");
        Set occupied=t|shift(t,1)|shift(t,2), candidates=0;
        for (int x=0;x<N;++x) if (!(occupied & bit(x)) && canAdd(occupied,x)) candidates|=bit(x);
        maxExtras=std::max(maxExtras,size(candidates));
        extend(t,k,occupied,candidates);
    }
    if (!input.eof() || counts.empty()) return 2;
    std::cout << "# starts size classes_under_translation labelled witness_mask\n";
    for (auto [key,c]:counts)
        std::cout << key.first << ' ' << key.second << ' ' << c << ' ' << N*c
                  << ' ' << decimal(examples[key]) << '\n';
    std::cerr << "largest individual extension pool " << maxExtras << '\n';
}
