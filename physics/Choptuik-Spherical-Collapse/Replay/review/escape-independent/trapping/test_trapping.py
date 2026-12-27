"""Numerical and structural challenges independent of the original verifier."""
import copy
import math
from pathlib import Path
import random
import struct
import subprocess

from flint import arb as R,ctx
import pytest
import importlib.util
import faces

_spec=importlib.util.spec_from_file_location('trap_proof',Path(__file__).with_name('proof.py'))
p=importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(p)

Q=p.Q
HERE=p.HERE


@pytest.fixture(scope='module')
def controls(tmp_path_factory):
    solver=tmp_path_factory.mktemp('traps')/'controls'
    subprocess.run(['clang++','-std=c++20','-O3','-frounding-math','-ffp-contract=off',
                    str(HERE/'controls.cpp'),'-o',str(solver)],check=True)
    return solver


def test_interval_arithmetic(controls):
    rng=random.Random(751)
    data=[]
    for i in range(4096):
        dyadic=lambda:rng.randrange(-2**52,2**52)*2.**rng.randrange(-70,-48)
        x=sorted([dyadic()/2,dyadic()/2])
        y=sorted([dyadic(),dyadic()])
        z=sorted([.5+abs(dyadic()),.5+abs(dyadic())])
        if i==0:
            x=[-8,8]
        if i==1:
            x=[-2.7,-1.8]
        if i==2:
            x=[1.9,2.1]
        if i==3:
            x=[-5e-324,1e-323]
        data.append((*x,*y,*z))
    raw=b''.join(struct.pack('=6d',*row) for row in data)
    out=subprocess.run([controls,'operations'],input=raw,capture_output=True,check=True)
    with ctx.workprec(256):
        for args,ans in zip(data,struct.iter_unpack('=18d',out.stdout),strict=True):
            l,h,a,b,x,y=map(Q,args)
            mult=[t*u for t in (l,h) for u in (a,b)]
            div=[t/u for t in (l,h) for u in (x,y)]
            bounds=[(min(mult),max(mult)),(-2*h,-2*l),(l-b,h-a),(l+a,h+b),
                    (0 if a<=0<=b else min(a*a,b*b),max(a*a,b*b)),
                    (min(div),max(div)),(1/y,1/x)]
            for j,(low,high) in enumerate(bounds):
                assert Q(ans[2*j])<=low<=high<=Q(ans[2*j+1])
            for lo,hi,enclosed in [(ans[14],ans[15],[R(t).exp() for t in args[:2]]),
                                    (ans[16],ans[17],[R(t).log() for t in args[-2:]])]:
                assert R(lo)<=enclosed[0] and R(hi)>=enclosed[1]


@pytest.mark.parametrize('sign',[-1,0,1])
def test_scalar_annulus(controls,sign):
    # Exact solution with prescribed trace. This isolates the annular equations.
    with ctx.workprec(224):
        c=R(sign)*4/9
        lam=R(18)/7 if sign else R(2)
        a=R(1)/10
        w0=lam*a
        d=2*c*c
        H=lambda i:a-R(i)*57/64000
        root=lambda h:(4*h*h+d*w0*w0).sqrt()
        pp=lambda h:c*w0/(h*root(h))
        def outward(t):
            return [math.nextafter(float(t.lower()),-math.inf),
                    math.nextafter(float(t.upper()),math.inf)]
        trace=b''.join(struct.pack('=2d',*outward(pp(H(i)).union(pp(H(i+1)))))
                       for i in range(64))
        result=subprocess.run([controls,'annulus'],input=trace,capture_output=True,check=True)
        data=list(map(float,result.stdout.split()))
        h=H(64)
        u=w0-root(h)
        du=4*h/root(h)
        S=((lam-u)**2-d*lam**2)/4
        J=lam*((1-d)*lam-u)/4
        V=-lam*c*u/(4*S.sqrt())
        q=(lam*du).log()
        for i,val in enumerate((S,J,V,q)):
            assert R(data[8+2*i])<=val<=R(data[9+2*i])


def test_real_face_reflection(tmp_path):
    solver=tmp_path/'run'
    p.compile_solver(solver)
    meta,fields=faces.read(30)
    d,conf=p.grid(30)
    launched=p.launch(solver,conf)
    for sign in (1,-1):
        data=[[l,[sign*x for x in m]] for l,m in fields]
        row=p.attempt(launched,data,0,d,*p.FULL)
        assert not isinstance(row,str)
        assert row[11]<0 and p.area(meta,0,d,row,conf)[-1]>p.LATTICE//40
    launched.stdin.close()
    assert launched.wait()==0


def test_bad_endpoints():
    atlas=p.json.loads((HERE/'atlas.json').read_text())
    records=p.json.loads((HERE/'leaves.json').read_text())
    for k in (14,8,-1):
        copyrows=copy.deepcopy(records)
        copyrows[0][0][k]=0
        with pytest.raises(ValueError):
            p.authenticate(atlas,copyrows)
    records[0].pop(0)
    with pytest.raises(ValueError):
        p.authenticate(atlas,records)


def test_budget_export(tmp_path):
    data=[['1/2000','1/2500'] for _ in range(47)]
    path=tmp_path/'errors.json'
    path.write_text(p.json.dumps(data))
    p.imports(path)
    data[-1][0]='0.00050000000000000001'
    path.write_text(p.json.dumps(data))
    with pytest.raises(ValueError):
        p.imports(path)
