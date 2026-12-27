"""Hostile edits to the interfaces must not certify."""
import pytest
import importlib.util
from pathlib import Path
spec=importlib.util.spec_from_file_location('stage4_interfaces',Path(__file__).with_name('verify.py'))
v=importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
get,join,verify_launch=v.get,v.join,v.verify_launch
from collect import verify_rows

def test_receipt():
    assert join()==get('certificate')

@pytest.mark.parametrize('change',['omit','double','edge','weak','log','angle','amplitude'])
def test_pressure(change):
    a=get('flow/paths')
    b=get('flow/launches')
    m=next(r for r in a if r['tag']=='m')
    p=next(r for r in a if r['tag']=='p')
    if change=='omit':a.pop()
    if change=='double':a[-1]=a[0]
    if change=='edge':m['peak'][17]=1
    if change=='weak':m['edge'][0]=.36
    if change=='log':p['final'][0]=.00051
    if change=='angle':p['bins']+=1
    if change=='amplitude':m['launch']='0'
    with pytest.raises(ValueError):verify_rows(a,b)

@pytest.mark.parametrize('change',['gap','underprice','jump','aperture'])
def test_family_contract(change):
    t=get('reset/transfer')
    w=get('window/certificate')
    if change=='gap':w['positive']['seed']='.01501'
    if change=='underprice':t['computed']['negative'][-1]='.00001'
    if change=='jump':w['negative']['edges'][0]['q']='.000001'
    if change=='aperture':w['positive']['step43']='.0003322'
    with pytest.raises(ValueError):
        verify_launch(get('flow/paths'),get('flow/launches'),t,w)
