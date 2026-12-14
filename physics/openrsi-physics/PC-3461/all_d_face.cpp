// ALL_D.md, section 3. A single-cut exclusion on the face D_0=0.
// Use only the regular series evaluation on each closed parameter box.
#define PC3461_FACE_LIBRARY
#include "verify_tail_faces.cpp"

int main() {
  checkEnvironment();
  constexpr int n = 16;
  constexpr double dr = .3125 / n, dt = .25 / n;
  double upper = -1000;
  for (int i = 0; i < n; ++i) {
    for (int j = 0; j < n; ++j) {
      // Sector 1 has r=P_0, t=g/P_0.
      I r((2 * i + 1) * dr, dr), t((2 * j + 1) * dt, dt);
      auto cut = initial(30, 1, .375, r, t);
      double bound = cut[1].hi();
      if (!(bound < -.1328125))
        return 1;
      upper = std::max(upper, bound);
    }
  }
  std::printf("PASS %d face boxes, p upper %.9g\n", n * n, upper);
}
