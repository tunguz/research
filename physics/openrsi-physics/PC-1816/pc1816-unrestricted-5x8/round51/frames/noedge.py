"""Additional projective 4 x 9 test when Alice has no cross-basis zeros."""

from pathlib import Path
import subprocess
import tempfile

from check_projective import HERE, keys, require, verify

# Reuse the same single-pattern, pair and cover routines with a different
# entry point, pinning the first Bob candidate in the unique dense orbit.
entry = r"""
int main(){
  for(int i=0;i<12;++i)
    for(int j=0;j<i;++j)
      if(i/3==j/3)join(G,i,j);
  for(int t=0;t<81;++t){
    int v=t;
    for(int x=0;x<4;++x){word[t]|=bit(3*x+v%3);v/=3;}
  }
  collect(0,{},0);
  sort(sets.begin(),sets.end(),[](const Data& a,const Data& b){
    if(weight(a.mask)!=weight(b.mask))return weight(a.mask)>weight(b.mask);
    return a.axes<b.axes;
  });
  if(sets.size()>64*blocks)throw runtime_error("candidate array bound");
  int pin=-1;
  for(int a=0;a<int(sets.size());++a){
    static_size[a]=weight(sets[a].mask);
    if(sets[a].axes==Pattern{6,9,577})pin=a;
    for(int b=0;b<a;++b)if(pair_ok(sets[a].axes,sets[b].axes)){
      compatible[a][b/64]|=uint64_t(1)<<(b%64);
      compatible[b][a/64]|=uint64_t(1)<<(a%64);
    }
  }
  if(pin<0||static_size[pin]!=10)throw runtime_error("missing pinned basis");
  trace.push_back(pin);
  cover(((Mask(1)<<81)-1)&~sets[pin].mask,8,compatible[pin]);
  cerr<<nodes<<" nodes, "<<emitted<<" minimal covers"<<endl;
}
"""


def main():
    source = (HERE / "projective.cpp").read_text()
    library, sep, _ = source.partition("int main(")
    require(sep, "missing projective search entry")
    with tempfile.TemporaryDirectory() as folder:
        binary = Path(folder) / "noedge"
        subprocess.run(
            [
                "c++",
                "-I",
                str(HERE),
                "-std=c++17",
                "-O3",
                "-x",
                "c++",
                "-",
                "-o",
                str(binary),
            ],
            input=library + entry,
            text=True,
            check=True,
        )
        text = subprocess.check_output([str(binary)], text=True)
    need = set()
    for line in text.splitlines():
        nums = list(map(int, line.split()))
        require(len(nums) == 27 and all(0 < t < 4096 for t in nums), "unexpected cover")
        groups = [nums[i : i + 3] for i in range(0, 27, 3)]
        a, b = keys.canonical("000111222333", groups)
        require(a == (3, 3, 3, 3), "bad relabelling")
        need.add(b)
    verify(9, need)


if __name__ == "__main__":
    main()
