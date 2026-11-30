// Extend a prescribed positive and negative set, using the same certified two-quota coloring search.
#define main original_quartic_driver
#include "producer.cpp"
#undef main

Mask parseWord(const std::string& word) {
    Mask value = 0;
    if (word.empty() || word.size() > 26) throw std::runtime_error("invalid field mask");
    for (char c : word) {
        int digit = c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'f' ? c - 'a' + 10 : -1;
        if (digit < 0 || value > (universe >> 4)) throw std::runtime_error("invalid field digit");
        value = value*16 + digit;
    }
    if (value & ~universe) throw std::runtime_error("field mask too large");
    return value;
}

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    std::ifstream input(argv[1]);
    std::ofstream output(argv[2]);
    if (!input || !output) return 2;
    std::string mode = argv[3];
    if (mode != "exclude" && mode != "baseline") return 2;
    static Geometry geometry(4);
    Mask half = 0;
    for (int x=1; x<P; ++x) half |= bit(x*x%P);
    std::string yes, no;
    unsigned int key, stage;
    while (input >> key >> stage >> yes >> no) {
        Mask fixed = parseWord(yes), absent = parseWord(no);
        if (fixed & absent) return 4;
        Mask available = universe & ~(fixed | absent);
        Joint::Graph graph;
        for (int i=0; i<P; ++i) graph[i] = universe & ~bit(i);
        for (Mask edge : geometry.progressions) {
            Mask missing = edge & ~fixed;
            if (!missing) return 4;
            if (pop(missing)==1) available &= ~missing;
            if (pop(missing)==2) {
                int x=first(missing), y=first(missing&~bit(x));
                graph[x] &= ~bit(y);
                graph[y] &= ~bit(x);
            }
        }
        Producer proof{geometry,half,31,22,output};
        proof.classify = mode == "baseline";
        output << "[" << key << "," << stage << ",";
        proof.visit(fixed,available,graph);
        output << "]\n";
        std::cout << key << " " << stage << " " << proof.leaves << " " << proof.exceptions << "\n";
    }
    return input.eof() ? 0 : 2;
}
