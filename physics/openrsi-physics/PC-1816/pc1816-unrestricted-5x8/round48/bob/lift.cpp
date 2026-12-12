#include "lift.hpp"
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    string line;
    while(getline(cin,line)){
        Lift g;g.raw=line;g.run();
    }
    cerr<<cases<<" "<<nodes<<" "<<dead<<" "<<more<<"\n";
    return 0;
}
