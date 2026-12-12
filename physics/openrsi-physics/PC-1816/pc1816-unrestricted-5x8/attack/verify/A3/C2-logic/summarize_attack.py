import sys, json
for line in open(sys.argv[1]):
    line=line.strip()
    if not line.startswith('{'): print(line); continue
    r=json.loads(line)
    b=r['barrier_best_with_dmin_ge_0.025']
    print(r['core'], r['settings'], r['n_edges'], r['exact_coincident'], r['rule'], '| plain %.1e'%r['plain_best']['res2'], 'dmin %.1e'%r['plain_best']['dmin'], 'cond %.0f'%r['plain_best']['condG'], 'n<1e-20', r['plain_n_res_below_1e-20'], 'maxdmin', r['plain_max_dmin_among_res_below_1e-20'], '| barrier', None if b is None else ('%.1e'%b['res2'], '%.3f'%b['dmin'], 'cond %.0f'%b['condG']), 'nb', r['barrier_n_with_dmin_ge_0.025'], '%.0fs'%r['time_s'])
