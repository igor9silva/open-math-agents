// Binary transport for the same colored leaves and branching decisions as the
// text transport. All integer fields have a specified little-endian encoding.
struct PackedCertificate {
    std::vector<unsigned char> tree;
    std::array<std::vector<Mask>,8> columns;
    unsigned used=0;
    bool hasWhole=false,hasSquare=false;

    void start() {
        tree.clear();
        for (auto& col:columns) col.clear();
        used=0;
        hasWhole=hasSquare=false;
    }
    void leaf(bool square,Mask can,const std::array<Mask,6>& planes) {
        tree.push_back(255);
        if (square) hasSquare=true; else hasWhole=true;
        columns[0].push_back(square?0:universe);
        columns[1].push_back(can);
        for (unsigned i=0;i<planes.size();++i) {
            columns[i+2].push_back(planes[i]);
            if (planes[i]) used=std::max(used,i+1);
        }
    }
    static void u32(std::ostream& out,uint32_t value) {
        unsigned char bytes[4];
        for (unsigned i=0;i<4;++i) bytes[i]=static_cast<unsigned char>(value>>(8*i));
        out.write(reinterpret_cast<const char*>(bytes),4);
    }
    static void column(std::ostream& out,const std::vector<Mask>& words) {
        static_assert(sizeof(Mask)==16);
        const uint32_t one=1;
        if (*reinterpret_cast<const unsigned char*>(&one)==1) {
            out.write(reinterpret_cast<const char*>(words.data()),words.size()*sizeof(Mask));
        } else {
            unsigned char bytes[16];
            for (Mask word:words) {
                for (unsigned i=0;i<16;++i) bytes[i]=static_cast<unsigned char>(word>>(8*i));
                out.write(reinterpret_cast<const char*>(bytes),16);
            }
        }
    }
    void finish(std::ostream& out,uint32_t w) const {
        const size_t n=columns[1].size();
        if (!n || n>2000000 || tree.size()!=2*n-1) throw std::runtime_error("invalid packed dimensions");
        const unsigned scope=hasWhole&&hasSquare?0:(hasWhole?1:2);
        u32(out,0x31435041);u32(out,w);u32(out,static_cast<uint32_t>(n));u32(out,scope);u32(out,used);
        out.write(reinterpret_cast<const char*>(tree.data()),tree.size());
        for (unsigned i=scope?1:0;i<used+2;++i) column(out,columns[i]);
        if (!out) throw std::runtime_error("failed to write packed certificate");
    }
};
