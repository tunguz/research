// Arithmetic checks and prescribed annulus traces. Compile separately.
#define TEST_DRIVER
#include "crossing.cpp"
int main(int argc,char** argv){
    if(argc!=2)return 1;
    if(string(argv[1])=="operations"){
        array<double,6> args;
        while(cin.read(reinterpret_cast<char*>(args.data()),sizeof(args))){
            auto [l,h,p,q,r,s]=args;
            I x(l,h),y(p,q),z(r,s);
            prepare();
            I answer[]={x*y,-2*x,x-y,x+y,sq(y),x/z,inv(z),exponential(x),logarithm(z)};
            finish();
            cout.write(reinterpret_cast<char*>(answer),sizeof(answer));
        }
        check(cin.eof()&&!cin.gcount(),"truncated");
    } else if(string(argv[1])=="annulus"){
        VF trace(times);
        static_assert(sizeof(I)==16);
        check(bool(cin.read(reinterpret_cast<char*>(trace.data()),sizeof(I)*times)),"trace");
        prepare();
        Report report;
        sweep(VF(513,I(0)),logarithm(4),trace,256,report,true);
        finish();
        print(report);
    } else return 1;
}
