"""Fail-closed end-to-end regeneration of the negative review in an empty directory."""
from argparse import ArgumentParser
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]


def cmd(*args,out=None):
    print("+",*args,flush=True)
    if out is None:
        subprocess.run(args,check=True)
    else:
        p=out.with_suffix(".partial")
        with p.open("xb") as f:
            subprocess.run(args,check=True,stdout=f)
        p.rename(out)


def py(file,*args,arb=False,out=None):
    options=["-B"] if arb else ["-B","-S"]
    cmd(sys.executable,*options,HERE/file,*args,out=out)


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("work",type=Path)
    parser.add_argument("--raw",type=Path,default=ROOT/"tmp")
    parser.add_argument("--jobs",type=int,default=16)
    parser.add_argument("--gmp",type=Path,help="non-system GMP prefix")
    parser.add_argument("--release",action="store_true",help="also validate the entire release raw tree")
    a=parser.parse_args()
    w,raw,jobs=a.work.resolve(),a.raw.resolve(),str(a.jobs)
    if a.jobs<=0:parser.error("positive job count required")
    w.mkdir(parents=True,exist_ok=False)
    py("inputs.py","--raw",raw,"--jobs",jobs,*(["--release"] if a.release else []))
    paths=[]
    if a.gmp:
        g=a.gmp.resolve()
        paths=["-isystem",g/"include",f"-L{g}/lib",f"-Wl,-rpath,{g}/lib"]
    cmd("clang++","-std=c++20","-O3",*paths,HERE/"node_costs.cpp","-lgmpxx","-lgmp","-o",w/"node_costs")
    py("make_nodes.py",w/"node_costs",w/"negative.ndjson","--jobs",jobs,"--raw",raw)
    py("defects.py",w/"defects.json",w/"negative.ndjson","--jobs",jobs,"--raw",raw)
    cmd("clang++","-std=c++20","-O3","-ffp-contract=off",HERE/"ranges.cpp","-lz","-o",w/"ranges_gen")
    cmd(w/"ranges_gen",raw,w/"ranges","all",jobs)
    py("run.py","--work",w,"--jobs",jobs)
    py("moving.py",raw,w,arb=True,out=w/"moving.json")
    py("early.py",out=w/"early.json")
    py("collect.py",w,"--raw",raw,out=w/"certificate.json")
    print("PASS_CONDITIONAL_NEGATIVE_SWEEPS",w/"certificate.json",flush=True)


if __name__=="__main__":
    main()
