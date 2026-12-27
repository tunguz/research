"""Exact implication from the newly calculated columns and nominal prices."""
from math import factorial
from run import Q, EDGES, BUDGETS, need, R

D = Q("0.0000151")
U = 24*D
M = Q("100.15346556405219474910905")
LOW, HIGH = M-Q("5.5e-14"), M+Q("5.5e-14")
BASE = Q("8.2e-38")
OFFSET = Q("2e-25")
WINDOW = {"pred":(".513137",".5131432"),"cut":(".51313",".51344")}
TIME = {"pred":(".51313725",".51314303"),"cut":(".51313999",".51342871")}


def ceiling(x,scale=10**12):
    return -(-Q(x)*scale//1)


def exp_upper(x):
    need(0<=x<=5,"exp domain")
    x=Q(ceiling(x,10**32),10**32)
    y=sum(x**i/factorial(i) for i in range(41))+2*x**41/factorial(41)
    return Q(ceiling(y,10**28),10**28)


def edge_pads(gain):
    # At n-5 use the quadratic entry hypothesis, for all earlier indices
    # the looser 8*|t_j| suffices because one more power of mu is available.
    need(0<gain<35,"base gain")
    r=U/LOW**4
    launch=max(8*r/LOW,r*(Q("3.0824")+Q("1.95e-15")+r*(Q(".192")+Q(".015"))))
    eps=launch*gain
    need(eps<Q("1e-9") and eps+Q("1e-17")<Q("1.1e-9") and
         eps<Q(".21")*(Q(".516")-Q(".513141")),"neighborhood")
    err=eps*(exp_upper(Q(".516")+Q("2.2")*(Q("1.723")+eps)+3*eps)+134+168)
    err+=13*(exp_upper(3*eps)-1)
    metric=Q("1.65")*(exp_upper((Q("3.84")+err/4)*err)-1)
    need(err<Q("1.7e-7") and metric<Q("1.1e-6"),"matched comparison")
    return dict(zip(("k","q","Q"),[ceiling(v) for v in (metric,err/2,err)]))


def join(reports):
    W=reports["weights"]
    need(0<Q(W["D"])<Q("3.0824") and 0<Q(W["Q"])<Q(".192"),"targets")
    pc=reports["pred"]["clock"]
    need(len(pc["clock_caps"])==10 and all(0<=Q(x)<=Q("1e-66") for x in pc["clock_caps"])
         and Q(pc["radius"])==Q(".00075") and 0<Q(pc["clock_tail"])<Q(".0012"),"clock jet")
    need(0<Q(reports["cut"]["clock"]["residual"])<Q("1.43e-20"),"clock residual")
    wave_pred=list(map(Q,reports["pred"]["nominal"]["weighted"]))
    wave_cut,=map(Q,reports["cut"]["nominal"]["weighted"])
    need(len(wave_pred)==5 and min(wave_pred)>0 and 0<wave_cut<41*Q("2e-23"),"wave residuals")
    need((1+Q("1.12e-15"))*Q("3.39e-90")*HIGH**43<U and
         1<LOW<HIGH<24/EDGES[0] and EDGES[-1]==24,"window")
    need(4*OFFSET>=Q("8e-13")**2,"shape split")
    for key,margin in (("pred",Q("1e-7")),("cut",Q("9e-6"))):
        g=reports[key]["guards"]
        a,b=map(Q,TIME[key])
        l,h=map(Q,g["window"])
        need(tuple(g["window"])==WINDOW[key] and
             Q(".512")<=l<l+margin<a<b<h-margin<h<=Q(".516") and
             Q(g["speed"])>Q("3.30") and Q(g["L_min"])>Q(".218") and
             Q(g["E_min"])>Q(".298"),"moving-section window")
        need(min(map(Q,reports[key]["gain"].values()))>=0 and
             Q(reports[key]["clock_gain"])>=0,"nonnegative gains")
    pg,cg=[r["gain"] for r in (reports["pred"],reports["cut"])]
    rows=[]
    for x,cap in zip(EDGES[1:],BUDGETS,strict=True):
        v=x*D
        r=v/LOW**4
        h=BASE+105*Q("1.85e-17")*r+Q(".015")*r*r
        for _ in range(4):
            need(r<R and h+BASE<Q("1e-11"),"predecessor input")
            z=r/Q(".00075")
            tail=z**10/(1-z)
            clock=Q("2e-66")+Q(".0012")*tail
            wave=sum(a*(r/R)**i for i,a in enumerate(wave_pred))
            need(clock+Q("1e-9")<Q("3.30e-7"),"clock margin")
            h=(Q(pg["forcing"])*(r*r+OFFSET)+Q(pg["input"])*(h+BASE)
               +wave+clock*Q(reports["pred"]["clock_gain"]))
            r*=M
        slip=v*max((M/LOW)**4-1,1-(M/HIGH)**4)
        h+=BASE+slip*(Q("3.084")+Q(".192")*(r+v))
        need(h<Q("1e-11") and Q("1.43e-20")+Q("1e-9")<Q("3.30")*Q("9e-6"),"cut input")
        price=(Q(cg["constant"])+x/24*Q(cg["normalized"])+h*Q(cg["input"])
               +wave_cut+Q("1.43e-20")*Q(reports["cut"]["clock_gain"])+41*Q("1e-14"))
        need(0<price<cap,("launch budget",x,float(price),float(cap)))
        rows.append({"right":str(x),"cut_input_e24":ceiling(h,10**24),
                     "price_e24":ceiling(price,10**24),"budget":str(cap),
                     "fraction_e12":ceiling(price/cap)})
    return rows
