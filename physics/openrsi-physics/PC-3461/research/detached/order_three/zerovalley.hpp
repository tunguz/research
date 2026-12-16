// A later target with G>=.8, r>0 is impossible. See zerovalley.md.
if (G.hi() <= .25 && A.hi() <= 0 && r.hi() <= 1.5) {
    static constexpr int valley[] = {243,243,234,220,205,189,174,158,144,131,118,106,96,86,77,69,62,55,50,44,39};
    for (int i = -8; i <= 12; i++)
        if (r.hi() <= i/8. && G.hi() <= valley[i+8]/1024.)
            return NODE;
}
