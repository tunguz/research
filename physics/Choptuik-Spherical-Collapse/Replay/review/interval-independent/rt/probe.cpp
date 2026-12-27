// Expose internal arithmetic without replacing any operation under test.
#include <cstring>
#if defined(RES)
#define main rt_original_main
#include "residual/res.cpp"
#undef main
extern "C" void pair_ops(W p,W g,const char* a,const char* b,W* out) {
    Mod f(p,g);
    W x=f.reduce(Z(a)), y=f.reduce(Z(b));
    unsigned i=0;
    for (W z : {x,y,f.add(x,y),f.sub(x,y),f.mul(x,y),f.twice(x),f.four(y),
                f.power(x,p-2)}) out[i++]=f.mul(z,1);
}
extern "C" void transform(W p,W g,int n,int inverse,W* data) {
    Mod f(p,g);
    Plan plan(f,n);
    for(int j=0;j<n;++j) data[j]=f.encode(data[j]);
    plan.transform(data,inverse);
    for(int j=0;j<n;++j) data[j]=f.mul(data[j],1);
}
extern "C" void centered(const W* pg,const W* residues,char* out) {
    vector<Mod> fields;
    vector<V> inputs;
    for(int i=0;i<22;i++){
        fields.emplace_back(pg[2*i],pg[2*i+1]);
        inputs.push_back(V{residues[i]});
    }
    Z result;
    Combine(fields).recover(result,inputs,0);
    auto s=result.get_str();
    demand(s.size()<500,"buffer");
    strcpy(out,s.c_str());
}
#elif defined(MATRIX)
#include "inverse/matrix.cpp"
extern "C" void floor71(const Raw* in,void* out) {
    Z value=fl(in->val());
    memcpy(out,&value,16);
}
#elif defined(BOX)
#include "exterior/box.cpp"
extern "C" void proposed(i64 x,i64 y,const void* a,const void* b,int w,i64* out) {
    Z rx,ry;
    memcpy(&rx,a,16);
    memcpy(&ry,b,16);
    auto z=trial(x,y,rx,ry,w);
    out[0]=z.x;
    out[1]=z.y;
}
#elif defined(DOT)
#include "inverse/dot.cpp"
#endif
