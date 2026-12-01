// Enumerate labelled start sets directly using forbidden subsets of size two to four.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <string>

namespace {
constexpr int N=101;
using Set=std::bitset<N>;
using Index=std::array<int,N>;
using Word=unsigned __int128;
Set pairEdge[N], tripleEdge[N][N], quadEdge[N][N][N];
std::array<uint64_t,N+1> labelled{};
std::array<std::set<Word>,2> classes;

void forbid(std::array<int,4> row) {
    std::sort(row.begin(),row.end());
    int n=std::unique(row.begin(),row.end())-row.begin();
    do {
        if (n==2) pairEdge[row[0]].set(row[1]);
        if (n==3) tripleEdge[row[0]][row[1]].set(row[2]);
        if (n==4) quadEdge[row[0]][row[1]][row[2]].set(row[3]);
    } while (std::next_permutation(row.begin(),row.begin()+n));
}

void makeEdges() {
    for (int a=0;a<N;++a) for (int d=1;d<N;++d) {
        std::array<int,4> point{a,(a+d)%N,(a+2*d)%N,(a+3*d)%N};
        for (int code=0;code<81;++code) {
            std::array<int,4> row;
            int digits=code;
            for (int i=0;i<4;++i) {
                row[i]=(point[i]+N-digits%3)%N;
                digits/=3;
            }
            forbid(row);
        }
    }
}

Word normal(const Index& points,int n) {
    Word least=~Word(0);
    for (int j=0;j<n;++j) {
        Word w=0;
        for (int i=0;i<n;++i) w|=Word(1)<<((points[i]+N-points[j])%N);
        least=std::min(least,w);
    }
    return least;
}

void search(Index& points,int n,Set candidates,int lower) {
    if (n>=8) {
        ++labelled[n];
        if (n<=9) classes[n-8].insert(normal(points,n));
    }
    int left=candidates.count();
    for (int x=lower;x<N && left+n>=8;++x) if (candidates[x]) {
        candidates.reset(x);
        --left;
        Set blocked=pairEdge[x];
        for (int i=0;i<n;++i) {
            blocked|=tripleEdge[x][points[i]];
            for (int j=0;j<i;++j) blocked|=quadEdge[x][points[i]][points[j]];
        }
        points[n]=x;
        search(points,n+1,candidates & ~blocked,x+1);
    }
}

std::string decimal(Word w) {
    if (w<10) return std::to_string(static_cast<unsigned>(w));
    return decimal(w/10)+static_cast<char>('0'+w%10);
}
}

int main(int argc,char **argv) {
    makeEdges();
    Index points{};
    search(points,0,~Set{},0);
    for (int k=8;k<=N;++k) if (labelled[k]) std::cout << k << ' ' << labelled[k] << '\n';
    if (argc==2) {
        std::ofstream out(argv[1]);
        for (int k=8;k<=9;++k) for (Word w:classes[k-8]) out << k << ' ' << decimal(w) << '\n';
        if (!out) return 2;
    }
}
