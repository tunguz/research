"""Fail-closed tests for assembly of the two independent Stage 3 grids."""
import json
from fractions import Fraction as Q
import pytest
import propagate as p
import rebuild as r


def read(name):
    return json.loads((p.HERE/name).read_bytes())


def test_receipt():
    receipt=read('receipt.json')
    assert receipt['driver']==r.digest(p.HERE/'rebuild.py')
    assert set(receipt['reports'])==set(r.REPORTS)
    for name,digest in receipt['reports'].items():
        assert digest==r.digest(p.HERE/name)
    for name,digest in receipt['inputs'].items():
        assert digest==r.digest(r.ROOT/name)
    assert receipt['inputs']['review/spectral-independent/certificate.json']==p.STAGE2


def test_staged_files(tmp_path):
    entries=r.stage(tmp_path)
    assert len(entries)==10
    assert {v.relative_to(tmp_path).as_posix() for v in tmp_path.rglob('*') if v.is_file()}==set(entries)
    assert all('reduced/' not in name for name in entries)
    assert not any((tmp_path/r.WHERE/v).exists() for v in r.REPORTS)


def test_primary_and_alternate():
    record=p.run()
    assert read('certificate.json')==record
    fine=read('refinement.json')
    assert record['mesh']==[2048,1024] and fine['mesh']==[2560,1152]
    assert record['bits']==144 and fine['bits']==176
    assert record['section']==fine['section']
    assert Q(fine['inward_floor'])>Q(record['inward_floor'])>Q('.06324')
    for extra in ('1e-4','.08'):
        new=fine['windows'][extra]
        base=record['windows'][extra]
        for name in ('U','V','W','D','C2_only','timing'):
            assert 0<Q(new['events']['1e-10'][name])<Q(base['events']['1e-10'][name])
    assert Q(record['windows']['1e-4']['events']['1e-10']['timing'])<Q('9.66e-6')


@pytest.mark.parametrize('bad',['omitted','repeat','mixed','sign','scale','tube','cone','raw'])
def test_bad_mesh_or_units(bad):
    a=read('axis.json')
    d=read('coefficients.json')
    rows=d['rows']
    if bad=='omitted':
        del rows[-1]
    elif bad=='repeat':
        rows[200]=rows[201]
    elif bad=='mixed':
        d['columns'][0]='mu'
    elif bad=='sign':
        rows[0][3]*=-1
    elif bad=='scale':
        d['scale']*=2
    elif bad=='tube':
        d['wave_limit']='.00201'
    elif bad=='cone':
        rows[0][-1]=d['scale']
    elif bad=='raw':
        d['raw']='other'
    with pytest.raises(ValueError):
        p.gains(d,a)


def test_horizons_and_stopping():
    a=read('axis.json')
    d=read('coefficients.json')
    short=p.gains(d,a)
    full=p.gains(d,a,Q('.08'))
    assert short['first']==full['first']==1441
    assert (short['stop'],full['stop'])==(3490,3595)
    with pytest.raises(ValueError,match='wave exit'):
        p.event(full,a,Q('4.1e-10'))
    with pytest.raises(ValueError,match='outside'):
        p.event(dict(short,extra=Q('1e-8')),a,Q('1e-10'))
    with pytest.raises(ValueError,match='end window'):
        p.gains(d,a,Q('.0800001'))
    # Monotonicity of the comparison separates the two regularity classes.
    altered=dict(full,gains=full['gains'][:4]+[full['gains'][4]*100])
    e=p.event(full,a,Q('1e-10'))
    f=p.event(altered,a,Q('1e-10'))
    assert e.pop('C2_only')!=f.pop('C2_only') and e==f


def test_bad_windows():
    for name in ('departure','interior','arrival','before','after','clock'):
        a=read('axis.json')
        a['windows'][name]='-0.1'
        with pytest.raises(ValueError):
            p.data_axis(a)
    a=read('axis.json')
    a['counts'][0]=0
    with pytest.raises(ValueError):
        p.data_axis(a)


def test_joins_and_collar():
    for key in ('phi','rank','orientation','collar','gauge','det'):
        a=read('axis.json')
        b=read('../spectral-independent/certificate.json')
        if key=='phi':
            a['phi'][0]='4.42'
        elif key=='rank':
            b['circle']['exterior_rank']=4
        elif key=='orientation':
            b['dominant']['tangent']='.1'
        elif key=='collar':
            a['collar']['input_upper']='1.001'
        elif key=='gauge':
            b['gauge'][1]='2.87'
        elif key=='det':
            a['jets']['det'][0]='0'
        with pytest.raises(ValueError):
            p.join(a,b)


def test_pin_stage2(monkeypatch):
    monkeypatch.setattr(p,'STAGE2','f'*64)
    with pytest.raises(ValueError,match='Stage 2 premise'):
        p.run()
