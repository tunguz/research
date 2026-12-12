// Exhaust the projective unitaries of F25^3. Coordinates and IDs are supplied
// by the independent Hermitian-plane builder in control25/verify.py.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>

using Vec = std::array<int, 3>;
using Mat = std::array<Vec, 3>; // columns
using Orbit = std::vector<int>;
constexpr int q2 = 25;
int add[q2][q2], mul[q2][q2], ray_id[q2*q2*q2];
std::map<Vec,int> basis_id;
std::vector<Vec> rays, bases;

void check(bool condition, const char *message) {
    if (!condition) throw std::runtime_error(message);
}
int key(Vec v) { return v[0]*625 + v[1]*25 + v[2]; }

Vec scale(int a, Vec v) {
    for (int &x:v) x=mul[a][x];
    return v;
}
Vec act(const Mat &m, Vec v) {
    Vec result{};
    for (int i=0;i<3;++i)
        result[i]=add[add[mul[m[0][i]][v[0]]][mul[m[1][i]][v[1]]]][mul[m[2][i]][v[2]]];
    return result;
}
Mat compose(const Mat &left, const Mat &right) {
    return {act(left,right[0]),act(left,right[1]),act(left,right[2])};
}
int basis(const Mat &columns) {
    Vec ids{ray_id[key(columns[0])],ray_id[key(columns[1])],ray_id[key(columns[2])]};
    std::sort(ids.begin(),ids.end());
    return basis_id.at(ids);
}
bool scalar(const Mat &m) {
    if (!m[0][0]) return false;
    for (int j=0;j<3;++j) for (int i=0;i<3;++i)
        if (m[j][i] != (i==j ? m[0][0] : 0)) return false;
    return true;
}

int main() {
    std::fill(std::begin(ray_id),std::end(ray_id),-1);
    int conjugate[q2];
    for (int &v:conjugate) std::cin >> v;
    for (auto &row:add) for (int &v:row) std::cin >> v;
    for (auto &row:mul) for (int &v:row) std::cin >> v;
    std::vector<int> phases;
    for (int v=1;v<q2;++v) if (mul[v][conjugate[v]]==1) phases.push_back(v);
    check(phases.size()==6,"unit phases");
    for (int i=0;i<525;++i) {
        Vec v;
        for (int &x:v) std::cin >> x;
        int norm=0;
        for (int x:v) norm=add[norm][mul[x][conjugate[x]]];
        int t=1;
        while (t<q2 && mul[norm][mul[t][conjugate[t]]]!=1) ++t;
        check(t<q2,"unit representative");
        rays.push_back(scale(t,v));
        for (int u=1;u<q2;++u) {
            int k=key(scale(u,v));
            check(ray_id[k]==-1,"duplicate ray");
            ray_id[k]=i;
        }
    }
    for (int i=0;i<1750;++i) {
        Vec b;
        for (int &x:b) std::cin >> x;
        bases.push_back(b);
        check(basis_id.emplace(b,i).second,"duplicate basis");
    }
    check(bool(std::cin),"incomplete finite geometry");
    const Mat eye{Vec{1,0,0},Vec{0,1,0},Vec{0,0,1}};
    const int anchor=basis(eye);
    int total=0, elements[8]{};
    std::vector<std::vector<int>> stabilizer;
    std::array<std::set<Orbit>,8> anchored;
    for (Vec frame:bases) do {
        for (int s:phases) for (int t:phases) {
            Mat g{rays[frame[0]],scale(s,rays[frame[1]]),scale(t,rays[frame[2]])};
            ++total;
            Mat power=g;
            std::array<Mat,7> powers;
            for (int k=1;k<=7;++k) {
                if (scalar(power)) {
                    if (k>=5) {
                        ++elements[k];
                        Orbit orbit{anchor};
                        for (int j=0;j<k-1;++j) orbit.push_back(basis(powers[j]));
                        std::sort(orbit.begin(),orbit.end());
                        if (std::adjacent_find(orbit.begin(),orbit.end())==orbit.end())
                            anchored[k].insert(orbit);
                    }
                    break;
                }
                powers[k-1]=power;
                if (k<7) power=compose(g,power);
            }
            if (basis(g)==anchor) {
                std::vector<int> action;
                for (Vec b:bases)
                    action.push_back(basis({act(g,rays[b[0]]),act(g,rays[b[1]]),act(g,rays[b[2]])}));
                check(std::set<int>(action.begin(),action.end()).size()==bases.size(),"basis permutation");
                stabilizer.push_back(std::move(action));
            }
        }
    } while (std::next_permutation(frame.begin(),frame.end()));
    check(total==378000 && stabilizer.size()==216,"unitary census");
    for (int m=5;m<=7;++m) {
        std::cout << "count " << m << ' ' << elements[m] << ' ' << anchored[m].size() << '\n';
        while (!anchored[m].empty()) {
            Orbit rep=*anchored[m].begin();
            std::set<Orbit> images;
            for (const auto &action:stabilizer) {
                Orbit image;
                for (int i:rep) image.push_back(action[i]);
                std::sort(image.begin(),image.end());
                images.insert(image);
            }
            for (const auto &image:images)
                check(anchored[m].erase(image)==1,"incomplete anchored orbit");
            std::cout << "rep " << m << ' ' << images.size();
            for (int i:rep) std::cout << ' ' << i;
            std::cout << '\n';
        }
    }
}
