// Search for a free set meeting both density requirements, given its
// entire intersection with the 25 nonzero fourth powers up to rotation.
#define ERDOS142_COLOR_LIBRARY
#include "color_extensions.cpp"
#include <string>

int main(int argc, char** argv) {
    if (argc != 5 && argc != 7) return 2;
    const int target = std::stoi(argv[1]);
    const int half_min = std::stoi(argv[2]);
    const int quarter_min = std::stoi(argv[3]);
    const int shard = argc == 7 ? std::stoi(argv[5]) : 0;
    const int shards = argc == 7 ? std::stoi(argv[6]) : 1;
    if (target < 1 || target > 101 || half_min < 0 || half_min > 50 ||
        quarter_min < 0 || quarter_min > 25 || shard < 0 || shard >= shards) return 2;
    std::ifstream input(argv[4]);
    if (!input) return 2;
    static Geometry geometry(4);
    std::array<int,25> points{};
    Mask quarter=0, half=0;
    for (int i=0, x=1; i<25; ++i, x=16*x%P) {
        points[i]=x;
        quarter |= bit(x);
        half |= bit(x) | bit(4*x%P);
    }
    std::array<uint64_t,26> roots{}, visits{}, worst{}, full{};
    int size;
    uint32_t word;
    unsigned long long eligible=0, processed=0;
    while (input >> size >> word) {
        if (word >= (1u<<25) || size != __builtin_popcount(word)) return 4;
        if (size < quarter_min) continue;
        if (eligible++ % shards != unsigned(shard)) continue;
        ++processed;
        Mask seed=0;
        for (int i=0; i<25; ++i) if ((word>>i)&1u) seed |= bit(points[i]);
        Mask available=universe & ~quarter;
        Joint::Graph graph;
        for (int i=0; i<P; ++i) graph[i]=universe & ~bit(i);
        for (Mask edge : geometry.progressions) {
            Mask missing=edge & ~seed;
            if (!missing) return 4;
            if (pop(missing)==1) available &= ~missing;
            if (pop(missing)==2) {
                int a=first(missing), b=first(missing & ~bit(a));
                graph[a] &= ~bit(b);
                graph[b] &= ~bit(a);
            }
        }
        Joint solver{geometry,half,half_min,target};
        if (solver.search(seed,available,graph)) {
            std::cout << "witness";
            for (int x=0; x<P; ++x) if (solver.witness & bit(x)) std::cout << " " << x;
            std::cout << "\n";
            return 3;
        }
        ++roots[size];
        visits[size]+=solver.nodes;
        worst[size]=std::max(worst[size],solver.nodes);
        full[size]+=solver.round;
    }
    if (!input.eof() || !processed) return 2;
    for (int k=quarter_min; k<=25; ++k) if (roots[k])
        std::cout << k << " " << roots[k] << " " << visits[k] << " " << worst[k] << " " << full[k] << "\n";
}
