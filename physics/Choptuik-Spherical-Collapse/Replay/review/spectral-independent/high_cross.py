"""Supplementary consistency test at the true turn with the trial chart."""
import sys
import high
from flint import arb, arb_mat, ctx

sys.path.insert(0, str(high.HERE.parent / 'trial-independent'))
import chart
sys.path.pop(0)


def run():
    ctx.prec = 384
    raw = high.dyadic.read()
    nu, _, turn = high.dyadic.run(raw)
    ref = chart.chart(chart.pullback(raw,nu,turn),nu)[:7]
    n = 2048
    cell = turn*n/(2*arb.pi())
    index = int(cell.floor().unique_fmpz())
    high.require(0<=index<n and index<cell<index+1, 'turn cell')
    with ctx.workprec(144):
        mesh = high.mesh(1024,n)
        (q,_),(phi,_) = [next(high.boxes(mesh,f,[index])) for f in mesh.fields]
        zs = high.setup(mesh,q,phi)
    coeffs = arb_mat([p.coeffs() for p in ref]).transpose()
    points = [(arb(1),zs[0]),(arb(0),zs[-1])]
    points.extend((1-(z.a+z.b)/2,z) for z in zs)
    for i in range(0,len(points),32):
        group = points[i:i+32]
        values = arb_mat([chart.chebyshev(2*x-1,chart.DEG) for x,z in group])*coeffs
        for j,(_,z) in enumerate(group):
            for k,test in enumerate((z.y,z.J,z.Jx,z.w,-z.J*z.wy,z.wy,-z.J*z.wyy)):
                high.require(values[j,k].rad()<arb(2)**-100 and test.contains(values[j,k]),
                             f'chart quantity {k} at point {i+j}')
    print(f'{len(points)*7} point enclosures passed in phase cell {index}')


if __name__ == '__main__':
    run()
