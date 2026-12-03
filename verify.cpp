#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <vector>
using Rows = std::array<int,4>;
int distance(const Rows &p) {
    int d = 9;
    for (unsigned u = 1; u < 16; ++u) {
        unsigned v = 0;
        for (int i = 0; i < 4; ++i) if ((u >> i) & 1) v ^= p[i];
        d = std::min(d, __builtin_popcount(u) + __builtin_popcount(v));
    }
    return d;
}
int direct_mod(int x, int m) { return ((x % m)+m)%m; }
Rows pattern(int m, int a, int b) {
    Rows r{};
    for (int i = 0; i < 20; ++i) {
        r[i/5] = 2*r[i/5] + (a & 1);
        int c = direct_mod(a-b*b,m);
        a=b; b=c;
    }
    return r;
}
std::array<int,5> plot(int m) {
    std::array<int,5> counts{};
    for (int a=0;a<m;++a) for (int b=0;b<m;++b) ++counts.at(distance(pattern(m,a,b)));
    return counts;
}
bool prime(int n) {
    if(n<2)return false;
    for(int k=2;k*k<=n;++k)if(n%k==0)return false;
    return true;
}
int main() {
    std::array<int,5> hist{};
    for(int i=0;i<(1<<20);++i) {
        Rows p{i&31,(i>>5)&31,(i>>10)&31,(i>>15)&31};
        ++hist.at(distance(p));
    }
    for(int d=1;d<=4;++d)std::cout<<"matrices d="<<d<<": "<<hist[d]<<'\n';
    assert((pattern(11,5,0)==Rows{21,25,26,22}));
    for(int m: {11,17,101,253,557,2001}) {
        auto c=plot(m);
        std::cout<<"m="<<m<<", successful "<<c[4]<<"/"<<m*m<<", best ";
        for(int i=4;i>=1;--i)if(c[i]){std::cout<<i<<'\n';break;}
    }
    for(bool usePrime : {true,false}) {
        int good=0,goodOdd=0,odd=0;
        std::vector<int> misses;
        for(int m=(usePrime?11:4),k=0;k<100;++m) {
            if(prime(m)!=usePrime)continue;
            ++k;
            auto c=plot(m);
            good+=c[4]>0;
            if(m%2){++odd;if(c[4]>0)++goodOdd;else misses.push_back(m);}
            else assert(!c[3]&&!c[4]);
        }
        std::cout<<(usePrime?"prime":"composite")<<": "<<good<<"/100, odd "<<goodOdd<<"/"<<odd<<", odd misses:";
        for(int m:misses)std::cout<<' '<<m;
        std::cout<<'\n';
    }
}
