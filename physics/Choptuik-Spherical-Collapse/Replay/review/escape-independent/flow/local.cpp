#include "sweep.cpp"
// Apply a nonnegative envelope to the seven raw fields, then optionally
// recover a pointwise bound on the field discrepancies from the state cost.
extern "C" int widen(int n,int sub,I* raw,const double* err,const double* grow,
                     const double* state,double* gifts){
    try{
        prepare();
        vector<Col> tmp(n);
        for(int j=0;j<n*sub*7;j++)raw[j]=raw[j].grow(grow[j%7]);
        if(state){
            for(int j=0;j<sub;j++)
                constraints(n,raw+n*j*7,err,*state,tmp.data(),nullptr,gifts);
        }
        finish();return 0;
    }catch(const exception& e){
        fprintf(stderr,"widen: %s\n",e.what());fesetround(FE_TONEAREST);
        return 1;
    }
}
