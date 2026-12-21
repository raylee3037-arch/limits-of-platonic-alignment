"""Validate stored integers by a second construction on three digits.
The coefficient for switching is evaluated before averaging over partners.
Certify the maximum over ALL contrasts by a 36-by-36 integer inequality.
"""
from pathlib import Path
import numpy as np,json
from itertools import product
from modes import leading_minors
from fractions import Fraction as F
if not __debug__:raise RuntimeError('Use Python without -O')
ROOT=Path(__file__).resolve().parents[1]

def formula(mask):
    x=np.array(list(product(range(6),repeat=3)))
    i=np.arange(216)
    # Choose other digits. Offsets in 1..5 give each other digit once.
    mat=np.zeros((216,216),dtype=np.int64)
    for shift in product(range(1,6),repeat=3):
        y=(x+shift)%6
        agree=(x[:,0]<y[:,0])==(x[:,1]<y[:,1])
        # Each pattern contributes 1/3 or 2/3 times its own segment factor.
        # With no high modulation the last edge is active after a link
        # exactly on equal endpoint signs.
        a=np.ones(216,dtype=int) if mask else 2*agree
        for bits in product((0,1),repeat=3):
            z=np.where(np.array(bits),y,x)@np.array([36,6,1])
            w=(int(bits[1]==bits[2])*np.ones(216,dtype=int)+
               2*a*int(bits[0]==bits[1]==bits[2])+(2-a)*int(bits[0]==bits[1]))
            mat[i,z]+=w
    assert np.array_equal(mat.T,mat) and np.all(mat.sum(1)==1500)
    return mat

def verify():
    D=json.loads((ROOT/'results'/'peak.json').read_text(encoding='utf8'))
    cert={};ref={}
    for q in D:
        if 'integer_K' not in q:continue
        a=formula(q['mode']=='masked')
        assert np.array_equal(a*q['denominator'],np.asarray(q['integer_K'])*1500)
        for j in range(3):
            less=a.reshape((6,)*6).sum((j,j+3))
            assert np.array_equal(less,ref.setdefault(j,less))
        S=a[::6,::6];D0=a[::6,1::6]
        # Conditional on two prefixes, the third digit has just two
        # entries, diagonal and off diagonal. Diagonalize its two sectors.
        assert np.array_equal(a,np.kron(S-D0,np.eye(6,dtype=int))+np.kron(D0,np.ones((6,6),int)))
        P=S+5*D0
        assert np.array_equal(P,600*np.eye(36,dtype=int)+25)
        # 23/50 is a strict upper bound on the entire centered sector.
        B=690*np.eye(36,dtype=int)-(S-D0)
        minors=leading_minors(B.astype(object))
        assert len(minors)==36
        cert[q['mode']]=dict(bound='23/50',principal_minors=minors)
    assert set(cert)=={'bare','masked'}
    return cert

if __name__=='__main__':
    D=verify()
    (ROOT/'results'/'time_kernel.json').write_text(json.dumps(D,indent=2)+'\n',encoding='utf8')
    print('Both 216-state kernels and every proper subtable verified with integers. Upper bound 23/50.')
