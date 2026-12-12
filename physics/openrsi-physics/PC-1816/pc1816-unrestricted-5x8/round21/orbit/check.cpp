// Replay the complete order-three orbit chart using outward-rounded integers.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

using Int = std::int64_t;
constexpr Int scale = 1 << 20;
struct Interval { Int lo, hi; };
constexpr Interval zero{0,0}, one{scale,scale};
constexpr Int root3_floor = 1816186;
static_assert(root3_floor*root3_floor <= 3*scale*scale &&
              (root3_floor+1)*(root3_floor+1) > 3*scale*scale);
constexpr Interval root3{root3_floor,root3_floor+1};

Int floor_ratio(Int n, Int d) { return n >= 0 ? n/d : -((-n+d-1)/d); }
Int ceiling_ratio(Int n, Int d) { return -floor_ratio(-n,d); }
Interval operator+(Interval a, Interval b) { return {a.lo+b.lo,a.hi+b.hi}; }
Interval operator-(Interval a, Interval b) { return {a.lo-b.hi,a.hi-b.lo}; }
Interval operator*(Int k, Interval b) {
    return k>=0 ? Interval{k*b.lo,k*b.hi} : Interval{k*b.hi,k*b.lo};
}
Interval operator*(Interval a, Interval b) {
    std::array<Int,4> p{a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi};
    return {floor_ratio(*std::min_element(p.begin(),p.end()),scale),
            ceiling_ratio(*std::max_element(p.begin(),p.end()),scale)};
}
Interval square(Interval a) {
    Int lo=std::max({Int(0),a.lo,-a.hi}), hi=std::max(-a.lo,a.hi);
    return {floor_ratio(lo*lo,scale),ceiling_ratio(hi*hi,scale)};
}
Interval reciprocal(Interval a) {
    if (a.lo<=0) throw std::runtime_error("nonpositive denominator");
    return {scale*scale/a.hi,ceiling_ratio(scale*scale,a.lo)};
}
Interval half(Interval a) { return {floor_ratio(a.lo,2),ceiling_ratio(a.hi,2)}; }
Interval unit_range(Interval a) { return {std::max(-scale,a.lo),std::min(scale,a.hi)}; }
Int middle(Interval a) { return (a.lo+a.hi)/2; }
Int integer_sqrt(Int n) {
    // The floating estimate only seeds the search. Both final comparisons are exact.
    Int k=static_cast<Int>(std::sqrt(static_cast<double>(n)));
    while (k*k>n) --k;
    while ((k+1)*(k+1)<=n) ++k;
    return k;
}

struct Complex { Interval re,im; };
using Box = std::array<Interval,4>;
using Ray = std::array<Complex,3>;
struct Geometry { std::array<Interval,3> axis; std::array<Ray,3> rotation; };
Geometry geometry(const Box& box) {
    auto [s,t,u,v]=box;
    Interval ss=square(s),tt=square(t),uv=square(u)+square(v);
    Interval den=reciprocal(one+ss+tt), norm=reciprocal(one+uv), st=(2*s)*t*den;
    std::array<Interval,3> r{unit_range((one-ss-tt)*den),unit_range((2*s)*den),unit_range((2*t)*den)};
    std::array<Interval,3> a{-1*r[1],unit_range(one-(2*ss)*den),-1*st};
    std::array<Interval,3> b{-1*r[2],-1*st,unit_range(one-(2*tt)*den)};
    Interval x=unit_range((2*u)*norm)*root3, y=unit_range((one-uv)*norm)*root3;
    Interval z=unit_range((2*v)*norm)*root3;
    Geometry g;
    g.axis=r;
    for (int i=0; i<3; ++i) for (int j=i; j<3; ++j) {
        Interval base=3*(i==j ? square(r[i]) : r[i]*r[j])-(i==j ? one : zero);
        Interval skew=zero;
        if (i!=j) skew=((j-i==1 ? 1 : -1)*r[3-i-j])*y;
        Interval aa=i==j ? square(a[i]) : a[i]*a[j];
        Interval bb=i==j ? square(b[i]) : b[i]*b[j];
        Interval im=unit_range(half(x*(a[i]*b[j]+b[i]*a[j])+z*(aa-bb)));
        g.rotation[i][j]={unit_range(half(base+skew)),im};
        g.rotation[j][i]={unit_range(half(base-skew)),im};
    }
    return g;
}
Box corner(const Box& box,int index) {
    Box point;
    for (int j=0; j<4; ++j) {
        Int x=(index>>j)&1 ? box[j].hi : box[j].lo;
        point[j]={x,x};
    }
    return point;
}
// Sum of squared widths in an axis pair, rounded up in scale units.
Int width_squared(const Box& box,int j) {
    Int a=box[j].hi-box[j].lo,b=box[j+1].hi-box[j+1].lo;
    return ceiling_ratio(a*a+b*b,scale);
}

using Coefficients=std::array<Int,9>;
using Field=std::array<Interval,9>;
struct Form { Coefficients adj; Int adj_norm; };
Int norm_bound(const Coefficients& h) {
    auto [a,b,c,x,y,z,w,j,k]=h;
    return std::max({std::abs(a)+std::abs(x)+std::abs(y)+std::abs(z)+std::abs(w),
                     std::abs(b)+std::abs(x)+std::abs(y)+std::abs(j)+std::abs(k),
                     std::abs(c)+std::abs(z)+std::abs(w)+std::abs(j)+std::abs(k)});
}
Form make_form(const Coefficients& h) {
    for (Int a:h) if (std::abs(a)>5000) throw std::runtime_error("coefficient range");
    auto [a,b,c,x,y,z,w,j,k]=h;
    Coefficients adj={b*c-j*j-k*k,a*c-z*z-w*w,a*b-x*x-y*y,
        z*j+w*k-x*c,w*j-z*k-y*c,x*j-y*k-z*b,x*k+y*j-w*b,
        z*x+w*y-a*j,w*x-z*y-a*k};
    Int tr=a+b+c;
    if (1000*tr>=-norm_bound(h) ||
        !((adj[0]>0 && tr>a)||(adj[1]>0 && tr>b)||(adj[2]>0 && tr>c)))
        throw std::runtime_error("invalid trace or coordinate-plane compression");
    return {adj,norm_bound(adj)};
}
Field projector(const Ray& ray) {
    Field f;
    for (int i=0;i<3;++i) f[i]=square(ray[i].re)+square(ray[i].im);
    int n=3;
    for (int i=0;i<3;++i) for (int j=i+1;j<3;++j) {
        auto a=ray[i], b=ray[j];
        f[n++]=2*(a.re*b.re+a.im*b.im);
        f[n++]=2*(a.im*b.re-a.re*b.im);
    }
    return f;
}
Int lower(const Coefficients& h,const Ray& ray) {
    Field f=projector(ray);
    Int result=0;
    for (int j=0;j<9;++j) result+=h[j]*(h[j]<0 ? f[j].hi : f[j].lo);
    return result;
}
Ray selected(const Geometry& g,int which) {
    Ray ray;
    for (int j=0;j<3;++j) {
        if (which==0) ray[j]={g.axis[j],zero};
        else if (which<=3) ray[j]=g.rotation[j][which-1];
        else {
            auto entry=g.rotation[which-4][j];
            ray[j]={entry.re,-1*entry.im};
        }
    }
    return ray;
}
bool separator(const Box& box,const Form& form) {
    Int a=width_squared(box,0), m=width_squared(box,2);
    Int e_axis=3*a*form.adj_norm, e_orbit=(10*a+3*m)*form.adj_norm;
    unsigned mask=127;
    for (int k=0;k<16;++k) {
        auto g=geometry(corner(box,k));
        for (int j=0;j<7;++j) {
            if ((mask & (1u<<j)) && lower(form.adj,selected(g,j))<=(j==0?e_axis:e_orbit))
                mask^=1u<<j;
        }
        if (!(mask&1) || !(mask&14) || !(mask&112)) return false;
    }
    return true;
}

using Word=std::array<int,3>;
struct ScalarTest { Word word; std::array<Int,3> coeff; Int score; };
ScalarTest choose_word(const Geometry& g,bool direct) {
    Int amplitude[3][3];
    for (int i=0;i<3;++i) for (int j=0;j<3;++j) {
        auto z=g.rotation[i][j];
        if (direct) amplitude[i][j]=integer_sqrt((square(z.re).lo+square(z.im).lo)*scale);
        else {
            Int a=middle(z.re), b=middle(z.im);
            amplitude[i][j]=integer_sqrt(a*a+b*b);
        }
    }
    ScalarTest best{};
    for (int i=0;i<3;++i) for (int j=i;j<3;++j) for (int k=i;k<3;++k) {
        Word w{i,j,k};
        std::array<Int,3> coeff;
        for (int l=0;l<3;++l) {
            Interval r=g.axis[w[l]];
            coeff[l]=(direct ? std::max(Int(0),r.lo) : middle(r))
                *amplitude[w[(l+1)%3]][w[(l+2)%3]]/scale;
        }
        auto [a,b,c]=coeff;
        Int f=a*a+b*b+c*c+a*b+b*c+c*a;
        if (f>best.score) best={w,coeff,f};
    }
    return best;
}
bool scalar_bound(const Box& box,bool direct) {
    Geometry g=geometry(box);
    auto test=choose_word(g,direct);
    if (direct) return 1000*test.score>1016*scale*scale;
    Word w=test.word;
    Int total=test.coeff[0]+test.coeff[1]+test.coeff[2];
    std::array<Int,3> re,im;
    for (int l=0;l<3;++l) {
        auto z=g.rotation[w[(l+1)%3]][w[(l+2)%3]];
        Int a=middle(z.re), b=middle(z.im), d=integer_sqrt(a*a+b*b)+1;
        re[l]=a*scale/d; im[l]=b*scale/d;
    }
    Int threshold=1016*scale*scale/1000+1+test.score
                 +4*total*(6*width_squared(box,0)+width_squared(box,2));
    for (int k=0;k<16;++k) {
        auto at=geometry(corner(box,k));
        Int value=0;
        for (int l=0;l<3;++l) {
            auto z=at.rotation[w[(l+1)%3]][w[(l+2)%3]]; auto r=at.axis[w[l]];
            Int lin=floor_ratio(re[l]*(re[l]<0?z.re.hi:z.re.lo)+
                                im[l]*(im[l]<0?z.im.hi:z.im.lo),scale);
            value+=(test.coeff[l]+total)*floor_ratio((lin<0?r.hi:r.lo)*lin,scale);
        }
        if (value<=threshold) return false;
    }
    return true;
}

class Verification {
    std::vector<Form> forms;
    std::istream& tape;
    std::array<Int,5> counts{};
    void visit(Box box,int depth) {
        if (depth>52) throw std::runtime_error("excessive depth");
        int x=tape.get(),y=tape.get();
        if (x<0 || y<0) throw std::runtime_error("incomplete tree");
        int tag=x+256*y;
        ++counts[std::min(tag,4)];
        if (tag==0) {
            int axis=0; Int widest=0;
            for (int j=0;j<4;++j) {
                Int width=(box[j].hi-box[j].lo)*(j<2?3:1);
                if (width>widest) { widest=width; axis=j; }
            }
            Int high=box[axis].hi,mid=middle(box[axis]);
            if (mid==box[axis].lo || mid==high) throw std::runtime_error("empty subdivision");
            box[axis].hi=mid; visit(box,depth+1);
            box[axis]={mid,high}; visit(box,depth+1);
            return;
        }
        if (tag==1) {
            auto [s,t,u,v]=box;
            if (!(t.lo>s.hi || s.lo*s.lo+t.lo*t.lo+2*s.lo*scale>scale*scale ||
                  (square(u)+square(v)).lo>scale)) throw std::runtime_error("domain pruning");
        } else if (tag<4) {
            if (!scalar_bound(box,tag==2)) throw std::runtime_error("four-state inequality");
        } else if (!separator(box,forms.at(tag-4))) throw std::runtime_error("word separator");
    }
public:
    explicit Verification(std::istream& input):tape(input){}
    void run(std::istream& matrices) {
        int n;
        if (!(matrices>>n) || n<1 || n>10000) throw std::runtime_error("form count");
        for (int i=0;i<n;++i) {
            Coefficients row;
            for (Int& v:row) if (!(matrices>>v)) throw std::runtime_error("missing coefficient");
            forms.push_back(make_form(row));
        }
        matrices>>std::ws;
        if (!matrices.eof()) throw std::runtime_error("surplus forms");
        visit({{{0,scale/2},{0,scale/2},{0,scale},{-scale,scale}}},0);
        if (tape.get()!=EOF) throw std::runtime_error("surplus tree data");
        std::cout<<"Complex order-three orbit: "<<forms.size()<<" forms, "<<counts[0]+1
                 <<" leaves ("<<counts[1]<<" outside, "<<counts[2]+counts[3]
                 <<" four-state, "<<counts[4]<<" Hermitian). All passed.\n";
    }
};
int main(int argc,char** argv) {
    if (argc!=2) throw std::runtime_error("expected matrix-file path");
    std::ifstream matrices(argv[1]);
    Verification(std::cin).run(matrices);
}
