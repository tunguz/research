/* Constant parameters let the compiler specialize the same integer recurrences used for screening. */
#define hh_series hh_series_generic
#define hh_time_poly hh_time_poly_generic
#include "fixed_flow.c"
#undef hh_series
#undef hh_time_poly
int hh_series(int Q,int d,int n,int mode,const Word *in,int ni,Word*out){
    if(Q!=96 || d!=2 || n!=24)return 0;
    if(mode==0)return hh_series_generic(96,2,24,0,in,ni,out);
    if(mode==1)return hh_series_generic(96,2,24,1,in,ni,out);
    return hh_series_generic(96,2,24,2,in,ni,out);
}
int hh_time_poly(int Q,int d,int n,const Word*in,Word*out){
    if(Q!=96 || d!=2 || n!=24)return 0;
    return hh_time_poly_generic(96,2,24,in,out);
}
