"""Relative argument principle search in the open growing half-plane."""
from count import Background, Blocks, Multi, np, partition


def make(tau,degrees,g,scale=4.,fix=0.,degree=None):
    p=Multi(Background(tau,scale=scale,degree=degree),g,tuple(degrees),trace_fix=fix)
    return Blocks(p)


def path(low,high,steps=48,arc=10):
    # Upper half of right semi-annulus, counterclockwise. First the
    # outer circle, then down the imaginary axis, then inner circle.
    arcpts=np.exp(1j*np.linspace(0,np.pi/2,arc,endpoint=False))
    z=np.r_[high*arcpts,1j*np.geomspace(high,low,steps+1),low*arcpts[::-1]]
    return z


def analyze(val):
    delta=np.diff(val)
    diff=np.angle(np.exp(1j*delta.imag))
    return dict(turn=diff.sum()/np.pi,coarse=np.angle(np.exp(1j*np.diff(val[::2]).imag)).sum()/np.pi,
                largest=np.max(abs(diff)),dl=np.max(abs(delta.real)),
                lo=val.real.min(),hi=val.real.max())
