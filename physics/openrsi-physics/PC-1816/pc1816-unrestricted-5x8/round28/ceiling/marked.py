"""Exact phase and transfer inequalities for a fifth support near a repeated ray."""
from fractions import Fraction as F

lower, upper = F(1,20), F(59,100)
radius, diagonal, coupling = F(1,140), F(1,25), F(5,2)
phase_margin = 4*diagonal*coupling**2-(1-diagonal**2)**2
cost = upper*(diagonal+2*coupling*radius+(1+coupling**2/diagonal)*radius**2)
if not (phase_margin >= 0 and cost < lower):
    raise ArithmeticError('phase or trace bound failed')
print(f'PASS marked fifth radius {radius}; trace margin {lower-cost}')
