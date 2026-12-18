// Order-one positive arc. Use the orientation of the nondegenerate end.
// The form on the fixed-Q variation in (G,A,b,U,V) is C0 + max(0,-V) C1.
// See limit_cone.md and the exact rational verifier limit_cone.py.
#pragma once

namespace limitcone {
constexpr int C0[5][5] = {
    {-5134, 10000, -10000, -10000, 3122},
    {10000, -10000, -7406, -10000, 4269},
    {-10000, -7406, 3650, 6341, -1182},
    {-10000, -10000, 6341, -10000, -10000},
    {3122, 4269, -1182, -10000, 6390},
};
constexpr int C1[5][5] = {
    {10000, 10000, 8260, -3128, -1649},
    {10000, 10000, 4125, 7342, -444},
    {8260, 4125, -288, 4246, -453},
    {-3128, 7342, 4246, -9999, 1799},
    {-1649, -444, -453, 1799, 895},
};
} // namespace limitcone
