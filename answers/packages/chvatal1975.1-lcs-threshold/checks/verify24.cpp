// Independent verifier for the binary width 24 corner certificate.
// Frazier, Hexagon 2612.00653v1, Sections 3 and 4 and Appendix D.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <limits>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <vector>
#ifdef __BMI2__
#include <immintrin.h>
#endif

using U = uint64_t;
using I = int64_t;
using Byte = unsigned char;
static_assert(std::endian::native == std::endian::little);
constexpr unsigned W = 12, A = 1u << W, all = A-1;
constexpr U arms = 2704156, buckets = 4196352, states = 6051259926ULL;
constexpr U words = 267701427, chunk = 4096, bytes = 29362135370ULL;
constexpr I S = I(1) << 30, R = 429603489, missing = std::numeric_limits<I>::min();

void require(bool condition, const char *message) {
    if (!condition) {
        std::fprintf(stderr, "Certificate check failed (%s)\n", message);
        std::exit(1);
    }
}

template<class T> T load(const Byte *p) {
    T value;
    std::memcpy(&value, p, sizeof value);
    return value;
}

struct Side { unsigned x, d; };
struct Pair { Side a, b; };

unsigned weight(unsigned d) { return std::popcount(d); }

unsigned row(unsigned y, unsigned d, unsigned b) {
    unsigned u = d | (b ? y : (all ^ y));
    return u & ~(u - (2*d+1));
}

// Read the next letter on side a. The low bit is the oldest position.
Pair advance(Side a, Side b, unsigned bit) {
    unsigned d = row(b.x, b.d, bit);
    unsigned carry = weight(d) - weight(b.d);
    return {{(a.x >> 1) | (bit << (W-1)), (a.d >> 1) | (carry << (W-1))},
            {b.x, d}};
}

U canonical(Side a, Side b) {
    auto pack = [](Side u, Side v, unsigned c) {
        auto erase = [c](Side p) { return (p.x ^ c) & ~(p.d & ~(p.d+1)); };
        unsigned x = erase(u), y = erase(v);
        if (x > y || (x == y && u.d > v.d)) {
            std::swap(x,y);
            std::swap(u,v);
        }
        return (U(x) << 36) | (U(y) << 24) | (u.d << 12) | v.d;
    };
    return std::min(pack(a,b,0),pack(a,b,all));
}

struct Masks {
    std::array<unsigned,A> rank{};
    std::array<std::vector<unsigned>,W+1> masks;
    std::array<unsigned,W+2> first{};

    Masks() {
        for (unsigned i=0; i<A; i++) {
            auto &l = masks[weight(i)];
            rank[i] = l.size();
            l.push_back(i);
        }
        for (unsigned k=0; k<=W; k++) {
            unsigned w = masks[k].size();
            first[k+1] = first[k] + w*w;
        }
        require(first.back() == arms, "mask ranks");
    }

    unsigned encode(unsigned u, unsigned v) const {
        unsigned k = weight(u);
        return first[k] + rank[u]*masks[k].size() + rank[v];
    }

    Pair decode(unsigned xy, unsigned i) const {
        unsigned k=0;
        while (first[k+1] <= i) k++;
        unsigned w = masks[k].size(), j = i-first[k];
        return {{xy >> W, masks[k][j/w]}, {xy & all, masks[k][j%w]}};
    }
};

const Masks masks;

// Index of set bit j in ascending order, with 0 denoting the first.
unsigned selectBit(U bits, unsigned j) {
#ifdef __BMI2__
    return std::countr_zero(_pdep_u64(U(1)<<j, bits));
#else
    while (j--) bits &= bits-1;
    return std::countr_zero(bits);
#endif
}

// A key with quotient h is a one preceded by h zeros in the high stream.
// Ten low bits per entry give the remainder. Build both indexes from the
// streams and bucket names, independently of the file's lookup tables.
struct Index {
    const Byte *file;
    std::array<I,W+1> offsets;
    std::vector<unsigned> bucket;
    std::vector<U> prefix, checkpoint;

    U high(U i) const { return load<U>(file+117465320+8*i); }
    unsigned low(U i) const {
        U bit = 10*i;
        return (load<uint16_t>(file+3644280664ULL+bit/8) >> (bit%8)) & 1023;
    }
    unsigned name(U i) const { return load<uint32_t>(file+67109088+4*i); }
    I value(U i, unsigned k) const {
        unsigned v = load<uint32_t>(file+11208355584ULL+3*i) & 0xffffff;
        return A*(offsets[k]+271LL*v);
    }

    explicit Index(const Byte *f): file(f), bucket(A*A,UINT32_MAX) {
        constexpr U header[] = {0x434f524e43525431ULL,W,24,30,states,R,586372405,271,
                                arms,buckets,10,words,173150491,945509365,18153779786};
        require(!std::memcmp(f,header,sizeof header),"layout and rate");
        for (unsigned k=0; k<=W; k++) {
            I u = load<I>(f+120+8*k);
            require(-496486956 <= u && u <= 7844514947LL,"potential range");
            offsets[k]=u;
        }
        for (unsigned i=0; i<buckets; i++) {
            unsigned xy=name(i);
            require(xy < A*A && bucket[xy]==UINT32_MAX,"bucket");
            bucket[xy]=i;
        }
        U count=0;
        checkpoint.reserve(words+1);
        for (U j=0; j<words; j++) {
            if (j%chunk==0) prefix.push_back(count);
            U h=high(j), zeros=64*j-count;
            unsigned z=std::popcount(~h);
            unsigned next=63-(zeros%64);
            if (next < z) checkpoint.push_back(64*j+selectBit(~h,next)+1);
            count+=64-z;
        }
        require(count==states && 64*words-count >= (arms*buckets+1023)/1024,"high stream");
    }

    U start(U h) const {
        U bit = h<64 ? 0 : checkpoint[h/64-1];
        unsigned skip=h%64;
        if (!skip) return bit;
        U j=bit/64, bits=(~high(j)) & (~U(0) << (bit%64));
        for (;;) {
            unsigned avail=std::popcount(bits);
            if (skip <= avail) return 64*j+selectBit(bits,skip-1)+1;
            skip-=avail;
            bits=~high(++j);
        }
    }

    I lookup(Side a, Side b) const {
        U code=canonical(a,b);
        unsigned id=bucket[code>>24];
        if (id==UINT32_MAX) return missing;
        U key=id*arms + masks.encode((code>>12)&all,code&all);
        U h=key/1024, bit=start(h);
        for (; (high(bit/64) >> (bit%64)) & 1; bit++) {
            U i=bit-h;
            if (low(i)==key%1024) return value(i,weight(a.d));
        }
        return missing;
    }
};

// Values have a common factor 2^W. A forced chain of length at most W
// consumes at most W binary averages. The depth check and the potential
// interval keep each intermediate value within 2^47 in absolute value.
I future(const Index &table, Pair p, unsigned depth) {
    unsigned u=weight(p.a.d), v=weight(p.b.d);
    if (u==v) return table.lookup(p.a,p.b);
    require(depth<W && (u+1==v || v+1==u),"forced move");
    if (u<v) std::swap(p.a,p.b);
    I left=future(table,advance(p.a,p.b,0),depth+1);
    if (left==missing) return missing;
    I right=future(table,advance(p.a,p.b,1),depth+1);
    if (right==missing) return missing;
    require((left+right)%2==0,"averaging");
    return (left+right)/2 + ((p.a.d&1) ? A*(S/2) : 0) - A*R;
}

bool passed(const Index &table, Side a, Side b, I potential) {
    I left=future(table,advance(a,b,0),0);
    if (left==missing) return false;
    I right=future(table,advance(a,b,1),0);
    if (right==missing) return false;
    I reward=(a.d&1) ? A*S : 0;
    return 2*(potential+A*R) <= left+right+reward;
}

void verify(const Index &table) {
    #pragma omp parallel for schedule(static)
    for (unsigned xy=0; xy<A*A; xy++) {
        require(table.lookup({xy>>W,0},{xy&all,0})!=missing,"initial state");
    }
    U inspected=0;
    #pragma omp parallel for schedule(dynamic,1) reduction(+:inspected)
    for (U block=0; block<table.prefix.size(); block++) {
        U rowIndex=table.prefix[block];
        for (U j=block*chunk; j<std::min(words,(block+1)*chunk); j++) {
            U entries=table.high(j);
            while (entries) {
                U pos=64*j+std::countr_zero(entries);
                U key=(pos-rowIndex)*1024+table.low(rowIndex);
                require(key<arms*buckets,"state key");
                unsigned xy=table.name(key/arms);
                auto [a,b]=masks.decode(xy,key%arms);
                require(canonical(a,b)==((U(xy)<<24)|(a.d<<12)|b.d),"representative");
                I u=table.value(rowIndex,weight(a.d));
                require(passed(table,a,b,u) || passed(table,b,a,u),"drift");
                entries &= entries-1;
                rowIndex++;
                inspected++;
            }
        }
    }
    require(inspected==states,"coverage");
    std::printf("Checked %llu entries. R=%lld S=%lld\n",
        (unsigned long long)inspected,(long long)R,(long long)S);
}

void selfTest() {
    for (unsigned i=0; i<arms; i++) {
        auto [a,b]=masks.decode(0,i);
        require(masks.encode(a.d,b.d)==i,"mask inverse");
    }
    #pragma omp parallel for schedule(static)
    for (unsigned input=0; input<A*A; input++) {
        unsigned y=input>>W, d=input&all;
        for (unsigned b : {0u,1u}) {
            unsigned above=0, current=0, result=0;
            for (unsigned j=0; j<W; j++) {
                unsigned match=((y>>j)&1)==b, old=current;
                current=std::max(current,above+match);
                above+=(d>>j)&1;
                current=std::max(current,above);
                require(current==old || current==old+1,"row increments");
                result|=(current-old)<<j;
            }
            require(above<=current && current<=above+1 && row(y,d,b)==result,"row rule");
        }
    }
    std::puts("Mask and row checks passed.");
}

int main(int argc, char **argv) {
    selfTest();
    if (argc==1) return 0;
    require(argc==2,"expected the path to w24.ecert");
    int fd=open(argv[1],O_RDONLY);
    struct stat st{};
    require(fd>=0 && fstat(fd,&st)==0 && st.st_size==static_cast<off_t>(bytes),"input file");
    void *data=mmap(nullptr,bytes,PROT_READ,MAP_PRIVATE,fd,0);
    close(fd);
    require(data!=MAP_FAILED,"file mapping");
    verify(Index(static_cast<const Byte *>(data)));
    munmap(data,bytes);
}
