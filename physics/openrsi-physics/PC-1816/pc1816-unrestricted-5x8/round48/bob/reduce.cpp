#include "canon.hpp"
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    map<Key,string> seen;
    string s;
    while(getline(cin,s)){
        Graph g;g.raw=s;
        g.parse();seen.emplace(g.canon(),s);
    }
    for(auto &p:seen)cout<<p.second<<'\n';
    cerr<<seen.size()<<'\n';
}
