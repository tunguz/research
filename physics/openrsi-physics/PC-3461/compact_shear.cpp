struct Shear {
  double a = 0, b = 0, t0 = 0, m0 = 0;
  I eval(Input x) const {
    if (!a && !b)
      return x.X;
    I v = I(x.X.x) + a * (I(x.t.x) - t0) + b * (I(x.m.x) - m0);
    assert(v.r < 0x1p-46);
    return I(v.x, wide(v.r + x.X.r + abs(a) * x.t.r + abs(b) * x.m.r));
  }
};
