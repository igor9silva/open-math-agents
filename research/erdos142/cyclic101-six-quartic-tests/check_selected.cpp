// Reuse the independent coloring auditor, requiring precisely the roots in the list.
#define main full_partition_driver
#include "CheckSquareCertificates.cpp"
#undef main

int main(int argc, char **argv) {
    try {
        require(argc == 3, "expected a root list and a binary forest");
        std::ifstream roots(argv[1]);
        require(roots.good(), "could not open root list");
        unsigned weight, word;
        std::set<unsigned> expected;
        while (roots >> weight >> word) {
            require(word < wordLimit && unsigned(__builtin_popcount(word)) == weight,
                    "invalid starting word");
            require(expected.insert(word).second, "repeated root in list");
        }
        require(roots.eof() && !expected.empty(), "invalid or empty list");
        Audit audit(0, 1);
        audit.file(argv[2]);
        require(audit.seen == expected, "certificates do not cover the specified roots");
        std::cout << "Independently checked " << audit.seen.size() << " roots, "
                  << audit.wholeLeaves << " whole bound leaves, " << audit.squareLeaves
                  << " square bound leaves and " << audit.recognizedLeaves
                  << " explicit models." << std::endl;
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
