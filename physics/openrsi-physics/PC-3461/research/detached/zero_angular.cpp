// Order-zero fixed-K derivative for negative initial curvature. See zero_angular.md.
#define PC3461_FIXED_K
#include "zero_divided.cpp"

int main(int argc, char**argv){
    using namespace orderzero;
    checkEnvironment();
    assert(argc==2||argc==6);
    int jobs=atoi(argv[1]);
    assert(jobs>0 && jobs<=32);
    if(argc==6){run(atoi(argv[2]),atoi(argv[3]),atoi(argv[4]),atoi(argv[5]),jobs);return 0;}
    puts("      g0 g1 q0 q1  boxes  splits bounds    G      v     cap tangent depth checks");
    int g[]={64,48,40,32,24,16,8,4,2,1};
    for(int i=1;i<10;i++)run(g[i],g[i-1],0,86,jobs);
    int low[]={0,1,16,24,32,36,40,42,44};
    for(int i=1;i<9;i++)run(0,1,low[i-1],low[i],jobs);
    int high[]={86,73,68,65,62,60,58};
    for(int i=1;i<7;i++)run(0,1,high[i],high[i-1],jobs);
    return 0;
}
