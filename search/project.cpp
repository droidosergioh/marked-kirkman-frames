// Optional discovery search for the projected data of Appendix G.
// C++17. No certificate is read. The eleventh feasible projection in
// this particular search was liftable. Print it on standard output.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using std::max;
using std::min;
using std::swap;
using std::vector;

namespace {
struct Random {
    std::uint32_t x = 14371915;
    std::uint32_t next() {
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        return x;
    }
    int operator()(int n) {
        return static_cast<int>((std::uint64_t(next()) * n) >> 32);
    }
    double uniform() { return next() * (1.0 / 4294967296.0); }
    void shuffle(vector<int>& v) {
        for (int i = 1; i < int(v.size()); ++i) swap(v[i], v[(*this)(i+1)]);
    }
} rng;

// Ordinary points have been projected onto 11 bundles with 4 labels.
// The remaining 4 points (44..47) are in the extra group.
int edge_type(int x, int y) {
    int i=x/4, j=y/4, a=x%4, b=y%4;
    if (i == j) {
        if (i == 11 || (a == b && a < 2)) return 0;
        return 97 + min(a,b)*4 + max(a,b);
    }
    if (i == 11 || j == 11) {
        if (i == 11) swap(a,b);
        return 81 + 4*a + b;
    }
    int d=(j-i+11)%11;
    if (2*d > 11) { swap(a,b); d=11-d; }
    return 1+16*(d-1)+4*a+b;
}
constexpr int length=198;
using Field = std::array<int,length>;
Field point, weight, row;
vector<int> locations[4][2][2];
int edge[48][48], counts[113], cost, size;

void adjust(int e, int change) {
    int old=counts[e];
    counts[e] += change;
    cost += max(0,counts[e]-3) - max(0,old-3);
}
void replace(int i, int value) {
    for (int j=i/3*3; j < i/3*3+3; ++j) {
        if (i == j) continue;
        adjust(edge[point[i]][point[j]],-weight[i]);
        adjust(edge[value][point[j]],weight[i]);
    }
    point[i]=value;
}
void put(int r, int heavy, int unmarked, int value) {
    if (size >= length) throw std::logic_error("too many entries");
    locations[r][heavy][unmarked].push_back(size);
    point[size]=value;
    weight[size]=heavy ? 3 : 1;
    row[size++]=r;
}

void start() {
    size=0;
    for (auto& level : locations)
        for (auto& side : level)
            for (auto& idx : side) idx.clear();
    // Two classes with fixed hole. Their short orbits are supplied separately.
    for (int r=0; r<2; ++r)
        for (int t : {1-r,2,3}) put(r,0,t>=2,rng(11)*4+t);
    for (int r=2; r<4; ++r) {
        vector<int> pool[2];
        for (int a=0; a<4; ++a)
            for (int i=1; i<=10; ++i) pool[a/2].push_back(4*i+a);
        for (auto& v : pool) rng.shuffle(v);
        // One all-marked and five mixed B triples, then A triples.
        for (int heavy=1; heavy>=0; --heavy) {
            if (!heavy) {
                for (int b=0; b<2; ++b) {
                    vector<int> values;
                    for (int x : pool[b]) for (int j=0; j<3; ++j) values.push_back(x);
                    for (int a=2*b; a<2*b+2; ++a)
                        values.insert(values.end(), {a,a,44+a});
                    pool[b].swap(values);
                }
                for (auto& v : pool) rng.shuffle(v);
            }
            int pure=heavy ? 1 : 8;
            int mixed=heavy ? 5 : 18;
            for (int k=0; k<pure+mixed; ++k)
                for (int j=0; j<3; ++j) {
                    int z=(k>=pure && j>0);
                    if (pool[z].empty()) throw std::logic_error("empty pool");
                    put(r,heavy,z,pool[z].back());
                    pool[z].pop_back();
                }
        }
    }
    if (size != length) throw std::logic_error("size");
    // Reserve all or part of capacity 3, depending on edge type.
    std::fill_n(counts,113,0);
    counts[0]=6;
    for (int e=81; e<=96; ++e) counts[e]=2;
    for (int e=97; e<=112; ++e) counts[e]=1+((e-97)%5==0);
    cost=0;
    for (int i=0; i<size; ++i) {
        int j=i/3*3+(i+1)%3;
        adjust(edge[point[i]][point[j]],weight[i]);
    }
}

int troublesome() {
    int offset=0;
    for (int i=0; i<24+size; ++i) {
        if (i==24) offset=rng(size);
        int j=i<24 ? rng(size) : (offset+i-24)%size;
        int k=j/3*3+(j+1)%3;
        if (counts[edge[point[j]][point[k]]]>3) return rng(2) ? j : k;
    }
    throw std::logic_error("no overfull edge");
}
bool reject(int old, double temperature) {
    return cost>old && rng.uniform()>=std::exp((old-cost)/temperature);
}
void trial(double temperature) {
    int x=rng(100)<90 ? troublesome() : rng(size);
    int r=row[x], a=point[x], heavy=weight[x]>1, z=a%4>=2, old=cost;
    if (r<2 && rng(2)) {
        replace(x,rng(11)*4+a%4);
        if (reject(old,temperature)) replace(x,a);
        return;
    }
    int kind=(r>=2 && rng(5)==0) ? !heavy : heavy;
    const auto& ids=locations[r][kind][z];
    if (ids.empty()) return;
    int y=ids[rng(int(ids.size()))], b=point[y];
    if (b==a) return;
    if (kind==heavy) {
        if (x/3==y/3) return;
        replace(x,b);
        replace(y,a);
        if (reject(old,heavy ? 1.14*temperature : temperature)) {
            replace(y,b);
            replace(x,a);
        }
    } else {
        // Swap a B point with all three copies of an A point.
        if (!heavy) { swap(x,y); swap(a,b); }
        if (b<4 || b>=44) return;
        vector<int> positions;
        for (int pos : locations[r][0][z]) if (point[pos]==b) positions.push_back(pos);
        if (positions.size()!=3) throw std::logic_error("wrong multiplicity");
        replace(x,b);
        for (int pos : positions) replace(pos,a);
        if (reject(old,1.1*temperature)) {
            replace(x,a);
            for (int pos : positions) replace(pos,b);
        }
    }
}
} // namespace

int main() {
    for (int x=0; x<48; ++x)
        for (int y=0; y<48; ++y) edge[x][y]=edge_type(x,y);
    constexpr int steps=610000;
    int found=0;
    for (int i=0; i<540; ++i) {
        start();
        double t=0.63;
        for (int j=0; j<steps && cost>0; ++j) {
            if (j%512==0) t=0.63*std::pow(0.143/0.63,double(j)/steps);
            trial(t);
        }
        if (cost!=0 || ++found!=11) continue;
        for (int j=0; j<size; j+=3)
            std::cout << row[j] << " " << weight[j] << " " << point[j] << " "
                      << point[j+1] << " " << point[j+2] << "\n";
        return 0;
    }
    std::cerr << "No result at this search limit\n";
    return 1;
}
