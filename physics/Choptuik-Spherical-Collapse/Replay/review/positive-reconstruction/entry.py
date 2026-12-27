"""A single quadratic entrance inequality over the entire positive phase interval."""
from atlas import read,F,check


def allowance(x):
    return (1+2*x+6*x*x)/10**12


def entrance(turn):
    inputs=read(turn/'templates/certificate.json')
    moving=read(turn/'moving.json')
    d=moving['units']
    check(d==2**172,'moving scale')
    def gains(side):
        r=moving['rows'][side]
        values=[F(v,d) for v in [*r['columns'],r['clock']]]
        check(min(values)>0,'positive gains')
        return values
    force,initial,clock=gains('predecessor')
    base,linear,cut,timing=gains('positive')
    def compress(name,r):
        # J(r x) <= a + b x + c x^2 by positivity, x <= 22.
        a,b,*tail=map(F,inputs['predecessor'][name])
        check(min(a,b,*tail)>=0,'coefficient sign')
        value=F(0)
        for coefficient in reversed(tail):
            value=coefficient+22*r*value
        return a,b*r,value*r*r
    def positive(name):
        c=list(map(F,inputs['positive'][name]))
        check(min(c)>=0,'nonnegative cut coefficients')
        return sum(c)
    def peak(z):
        return z[0]+22*z[1]+484*z[2]
    m=F('100.15346556405219474910905')
    lo,hi=m-F('5.5e-14'),m+F('5.5e-14')
    eps=F('.0000151')
    tiny=41*F('2e-39')
    r=eps/lo**4
    h=[tiny,105*F('1.85e-17')*r,F('.015')*r*r]
    for _ in range(4):
        check(22*r<F('3.63e-6') and peak(h)+tiny<F('1e-11'),'predecessor ball')
        forcing=[F('2e-25'),0,r*r]
        wave,time=compress('wave',r),compress('clock',r)
        check(peak(time)+F('1e-9')<F('3.30e-7'),'moving window')
        h[0]+=tiny
        h=[initial*u+force*v+w+clock*z for u,v,w,z in zip(h,forcing,wave,time,strict=True)]
        r*=m
    drift=eps*max((m/lo)**4-1,1-(m/hi)**4)
    h[0]+=tiny
    h[1]+=drift*F('3.0824')
    h[2]+=drift*F('.192')*(eps+r)
    check(peak(h)<F('1e-11') and positive('clock')+F('1e-9')<F('3.30')*F('9e-6'),
          'positive ball and window')
    fits=list(map(F,inputs['refits']))
    check(len(fits)==3 and min(fits)>=0,'refits')
    out=[cut*z for z in h]
    out[0]+=base+positive('wave')+timing*positive('clock')+max(fits)+41*F('1e-14')
    out[1]+=linear/24
    caps=list(map(F,('.411','1.996','2.981')))
    check(all(0<c*10**12<k for c,k in zip(out,caps,strict=True)),'entrance coefficients')
    # Strict positivity of .62 (1+2x+6x^2) - (a+b x+c x^2) on R.
    a,b,c=[F('.62')*v-y for v,y in zip([1,2,6],caps)]
    check(c>0 and b*b<4*a*c,'global entrance ratio')
    return dict(upper_1e12=list(map(str,caps)),ratio_upper='.62',
                allowance_1e12=[1,2,6])
