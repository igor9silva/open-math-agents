// Local search in a cyclic group of odd order with no element of order 2 or 3.
// Only a search for witnesses; every record is checked separately from scratch.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

constexpr int n = 101 * 101;

int residue(int x) {
    x %= n;
    return x >= 0 ? x : x+n;
}

struct Search {
    std::array<bool,n> present{};
    std::array<int,n> hits{};
    std::array<unsigned,n> signature{};
    std::mt19937 rng;
    int width;
    int count = 0;

    Search(unsigned seed, int limit) : rng(seed), width(limit) {
        if (width<1 || width>n) throw std::runtime_error("width outside the cyclic group");
    }

    // For each other vertex of an incident edge, its counter changes exactly
    // when the remaining two vertices of the edge are occupied. XOR keeps
    // the identity of the edge recoverable whenever the counter equals one.
    void toggle(int x, bool insert) {
        if (present[x] == insert || (insert && hits[x] != 0))
            throw std::logic_error("invalid move");
        int change = insert ? 1 : -1;
        for (int d=1; d<=n/2; ++d) {
            std::array<int,7> sites;
            sites[3] = x;
            for (int i=1; i<=3; ++i) {
                int l=sites[4-i]-d, r=sites[2+i]+d;
                sites[3-i] = l < 0 ? l+n : l;
                sites[3+i] = r >= n ? r-n : r;
            }
            for (int j=0; j<4; ++j) {
                int first=3-j;
                int a=(j+1)%4, b=(j+2)%4, c=(j+3)%4;
                int pa=sites[first+a], pb=sites[first+b], pc=sites[first+c];
                auto update=[&](int v,int k) {
                    hits[v] += change;
                    signature[v] ^= unsigned(4*d + k);
                };
                if (present[pb] && present[pc]) update(pa,a);
                if (present[pa] && present[pc]) update(pb,b);
                if (present[pa] && present[pb]) update(pc,c);
            }
        }
        present[x]=insert;
        count+=change;
    }

    std::vector<int> points() const {
        std::vector<int> out;
        for (int x=0; x<n; ++x) if (present[x]) out.push_back(x);
        return out;
    }

    void fill(const std::array<bool,n>& defer) {
        std::vector<int> choices;
        for (int x=0; x<width; ++x) if (!present[x] && !hits[x]) choices.push_back(x);
        std::shuffle(choices.begin(),choices.end(),rng);
        std::stable_partition(choices.begin(),choices.end(),[&](int x){return !defer[x];});
        for (int x:choices) if (!hits[x]) toggle(x,true);
    }

    int choose_removal(unsigned randomness) {
        std::array<int,n> gains{};
        for (int x=0; x<width; ++x) if (!present[x] && hits[x]==1) {
            unsigned code=signature[x];
            int d=code/4, j=code%4;
            if (d<1 || d>n/2) throw std::logic_error("bad unique edge");
            for (int i=0; i<4; ++i) if (i!=j) {
                int y=residue(x+(i-j)*d);
                if (!present[y]) throw std::logic_error("missing blocker");
                ++gains[y];
            }
        }
        int best=-1, largest=-1;
        for (int x=0; x<n; ++x) if (present[x]) {
            int value=32*gains[x]+int(rng()%randomness);
            if (value>largest) { best=x; largest=value; }
        }
        return best;
    }

    void restore(const std::vector<int>& saved) {
        std::array<bool,n> target{};
        for (int x:saved) target[x]=true;
        for (int x=0; x<n; ++x) if (present[x] && !target[x]) toggle(x,false);
        for (int x:saved) if (!present[x]) toggle(x,true);
    }
};

void verify_and_write(const std::vector<int>& points,const char* file) {
    std::array<bool,n> inside{};
    for (int x:points) inside[x]=true;
    for (int a:points) for (int b:points) {
        if (a!=b && inside[residue(2*b-a)] && inside[residue(3*b-2*a)])
            throw std::logic_error("record contains an arithmetic progression");
    }
    std::string next=std::string(file)+".new";
    std::ofstream out(next);
    for (int x:points) out << x << ' ';
    out << '\n';
    out.close();
    if (!out || std::rename(next.c_str(),file)!=0) throw std::runtime_error("cannot write record");
}

int main(int argc,char** argv) {
    if (argc!=5 && argc!=6) {
        std::cerr << "usage: exchanges initial.txt record.txt random-seed rounds [allowed-width]\n";
        return 2;
    }
    std::ifstream input(argv[1]);
    Search s(std::stoul(argv[3]),argc==6 ? std::stoi(argv[5]) : n);
    int x;
    while (input>>x) {
        if (x<0 || x>=s.width) throw std::runtime_error("invalid input point");
        s.toggle(x,true);
    }
    if (!input.eof() || s.count==0) throw std::runtime_error("invalid initial set");
    std::array<bool,n> none{};
    s.fill(none);
    auto record=s.points();
    verify_and_write(record,argv[2]);
    int stale=0, rounds=std::stoi(argv[4]);
    for (int turn=0; turn<rounds; ++turn) {
        int edits=1;
        if (stale>20 && s.rng()%4==0) edits=2+s.rng()%5;
        if (stale>100 && s.rng()%12==0) edits=6+s.rng()%12;
        if (stale>170 && s.rng()%24==0) s.restore(record);
        std::array<bool,n> defer{};
        for (int k=0; k<edits; ++k) {
            int chosen=s.choose_removal(k==0 && edits==1 ? 48 : 160);
            defer[chosen]=true;
            s.toggle(chosen,false);
        }
        s.fill(defer);
        if (s.count>int(record.size())) {
            record=s.points();
            verify_and_write(record,argv[2]);
            std::cout << "round " << turn << ": verified " << s.count << " points" << std::endl;
            stale=0;
        } else ++stale;
    }
    std::cout << "completed " << rounds << " rounds, best " << record.size() << std::endl;
}
