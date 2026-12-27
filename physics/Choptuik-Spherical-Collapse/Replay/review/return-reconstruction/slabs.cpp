// Generate one independent enclosure per optical phase slab.
#include "bounds.hpp"
#include <iostream>
#include <thread>
#include <atomic>
#include <mutex>
int main(int argc,char** argv){
    try{
        ensure(argc==3,"usage: slabs synthesis.bin jobs");
        Spectrum s(argv[1]);
        int n=std::stoi(argv[2]);
        ensure(0<n&&n<=64,"worker count");
        vector<Table> rows(s.nt);
        vector<std::thread> team;
        std::atomic<bool> ok=true;
        std::mutex log;
        for(int h=0;h<n;h++){
            team.emplace_back([&,h]{
                int i=h*s.nt/n;
                try{
                    auto a=s.slice(i);
                    for(;i<(h+1)*s.nt/n&&ok;++i){
                        auto b=s.slice(i+1);
                        Geometry g(s,i,a,b);
                        rows[i]=Measure(g).compute();
                        a.swap(b);
                    }
                }catch(const std::exception& e){
                    ok=false;
                    std::lock_guard<std::mutex> lock(log);
                    std::cerr<<"slab "<<i<<": "<<e.what()<<'\n';
                }
            });
        }
        for(auto& t:team)t.join();
        ensure(ok,"slab failure");
        std::cout<<"{\"nt\":"<<s.nt<<",\"nr\":"<<s.nr<<",\"units\":"<<unit<<",\"rows\":[";
        for(int i=0;i<s.nt;i++){
            std::cout<<(i?",[":"[");
            for(int k=0;k<14;k++)std::cout<<(k?",":"")<<rows[i].h[k];
            std::cout<<"]";
        }
        std::cout<<"],\"clock_lower\":[";
        for(int i=0;i<s.nt;i++)std::cout<<(i?",":"")<<rows[i].clock_lower;
        std::cout<<"]}\n";
    }catch(const std::exception& e){
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
