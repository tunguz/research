  auto mul = [&](const T &x0, const T &x1) { return R.mul(x0, x1); };
  T gp = mul(G,P), gd = mul(G,D), pd = mul(P,D), bt[36]{};
  bt[0] = gp;
  bt[1] = R.scale(R.plus(mul(R.plus(R.scale(G,2),one,-1),gp),gd),2*x);
  T coeff = R.plus(P,mul(z,R.plus(one,G,-4)));
  bt[2] = R.scale(R.plus(R.plus(pd,mul(z,gd),-4),mul(coeff,gp),2),x*x*.5);
  for (int n = 0; n <= N; ++n) {
    Acc v;
    for (int j = 0; j <= n; ++j)
      v.prod(w[j], bt[n-j]);
    bt[n+3] = R.scale(v.finish(x*x*x/((n+1)*(n+2)*(n+3)),u),-1);
  }
  Acc bs, bfs;
  double sb = 0, rem = 0;
  for (int n = 0; n <= N+3; ++n) {
    bs.add(1.,bt[n]);
    bfs.add(n,bt[n]);
    sb += wt(bt[n]);
    for (int j = max(0,N+1-n); j <= N; ++j)
      rem += wt(bt[n])*wt(w[j]);
  }
  T bv = bs.finish(1.,u), bf = bfs.finish(1./x,u);
  I mw = wide(Wsum+wtW), residual = wide(rem+wtW*sb);
  I den = I((N+2)*(N+3)*(N+4))-x*x*x*mw;
  if (den.lo() <= 0)
    throw Bad{};
  I rb = x*x*x*residual/den;
  I rbf = x*x*(residual+mw*rb)/((N+2)*(N+3));
  R.grow(bv,rb.hi());
  R.grow(bf,rbf.hi());
  T iG = R.pow(mG), ib = R.pow(bv), H = R.pow(R.scale(Q,.5),.5);
  T L = mul(bv,mul(iG,iG));
  T J = R.scale(mul(mul(gp,D),mul(mG,mul(ib,ib))),2);
  T a0 = mul(F,iG), a1 = mul(bf,ib);
  T p = mul(H,R.plus(a0,a1)), h0 = mul(H,R.plus(a1,a0,-2));
  JT state = {mul(R.scale(Qx,.25), R.pow(H)), p, L, h0, J};
