#!/usr/bin/env python3
"""Collect the C6 verification numbers into results/findings.json (no new computation)."""
import json, os
H = os.path.dirname(os.path.abspath(__file__)); R = os.path.join(H, 'results')
L = lambda f: json.load(open(os.path.join(R, f))) if os.path.exists(os.path.join(R, f)) else None
g9, g6 = 1 / 900, 1 / 676
f = {
 'closed_forms': {'4x11 (g3=1/900)': {'2g3^3': 2 * g9 ** 3, '2g3^4': 2 * g9 ** 4, 'g3^2': g9 ** 2},
                  '5x8 (g3=1/676)': {'2g3^3': 2 * g6 ** 3, '2g3^4': 2 * g6 ** 4, 'g3^2': g6 ** 2}},
 'class_values_own_code': {
   'core0_class_s2=1': {'g3=1/900': 2.7389151371e-09, 'g3=1/676': 6.4599048019e-09,
                        'ratio_to_2g3^3': [0.99833457, 0.99778325],
                        'cubic_fit_ratio': '1 - 1.5000 g3 + 0.999 g3^2 - 0.29 g3^3 (8 states, g3 in [1/900, 0.09])'},
   'core15_core22_class': {'g3=1/900': 3.0483007522e-12, 'ratio_to_2g3^4': 0.99999506,
                           'cubic_fit_ratio': '1 + 0.0000 g3 - 4.010 g3^2 + 0.84 g3^3 (g3 in [1/900, 0.04])',
                           '5x8 value g3=1/676 (cores 4,5,35,40,49,133 polished)': 9.5772188237e-12},
   'g3^2_cores_triangle_corner': {'core17_g3=1/900': 1.2338608842e-06, 'core27_g3=1/900': 1.2338559965e-06,
                                  'ratio_to_g3^2': [0.999427, 0.999423],
                                  'core17_s2=1_ratio_fit': '1 - 0.0000 g3 - 0.600 g3^2',
                                  'core17_vs_core27_at_g3=0.04_corner': [1.5660367103e-03, 1.5545816786e-03]},
   'core8': {'own_polish_at_table_state': 2.7377797911e-09, 'at_s2=1_continuation_ratio_2g3^3': 0.998058}},
 'core15_edge_flatness_own': L('edge_flat_4x11.json'),
 'per_core_table_vs_own': L('compare_forms.json'),
 'exact_note_core0': ('edges a0-c0, a1-b1, a2-b1, b0-c0, b2-c0 (settings 1,2,3 as A,B,C): G c0 in span(b1) '
                      '=> a0^* b1 = 0; G b1 in span(a0) => b1^* G b1 = 0, impossible for G > 0; '
                      'realizable at g3 = 0 only with b1 = c0 = e3'),
}
json.dump(f, open(os.path.join(R, 'findings.json'), 'w'), indent=1)
print('written')
