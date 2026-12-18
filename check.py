"""Independent exact certificates for the covering array lower bounds. Python 3.10+, no packages.
Run python check.py [source.zip]. See Proof.md for the deduction.
Optional archive is Smolen, Zenodo 25096169. No downloaded code is run.
"""
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
from math import isqrt
from pathlib import Path
from hashlib import md5
import sys, re, zipfile, gzip, csv, io

if not __debug__:
    raise RuntimeError("Assertions required")

def atan(n,m):
    return sum(F((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(m))

# Machin formula and alternating series. tan(4 atan(1/5))=120/119.
lo,hi=F(3141592653589,10**12),F(3141592653590,10**12)
assert lo < 16*atan(5,10)-4*atan(239,3) < 16*atan(5,11)-4*atan(239,4) < hi
assert 9*hi**2*F(14230906,10**7)**3 < 256 < 9*lo**2*F(14230907,10**7)**3
# Enclose unique positive root for k=2v, compare with 1-sqrt(2c^3).
def sqrt_interval(a):
    s=10**16
    r=isqrt(int(a*s*s))
    assert r*r <= a*s*s < (r+1)**2
    return F(r,s), F(r+1,s)
a,b=F(37865599,10**8),F(37865600,10**8)
assert 9*hi**2*a**3 < 16*(1-sqrt_interval(2*a**3)[1])**3
assert 9*lo**2*b**3 > 16*(1-sqrt_interval(2*b**3)[0])**3
print("Constants enclosed at (1.4230906,1.4230907) and (0.37865599,0.37865600)")

def params(v,k,e):
    n=v*v+e
    d=k*(v-1)+1-n
    q=k*(k-1)*e
    return n,d,q,2*n*d-q

def corollaries():
    # 1B and 2A. Proof.md gives a cube-root majorant valid for BOTH
    # constants C <= u. x=v^(-1/3) <= u/4. No Bernstein conversion.
    u=F(178,125)
    h=u/4
    assert F(4,3)<u and 9*lo**2*u**3>256
    assert F(7,3)+F(2,3)*h**3 < 3
    assert 4/u-11*u/6>0
    assert F(22,3)>4*h+u*h**2/2+2*u*h**5+u*u*h**3
    # 1A. For v>=12^3 use 1B. For smaller v enumerate every E.
    count=0
    for v in range(134,12**3):
        k=v+2
        e=1
        while (e+1)**3<v*v:
            e+=1
        t=2*v//(3*e)
        c=isqrt(8*t*(v-1-e+2*t))
        assert v+2*e+3*e*e<=v*v
        for j in range(1,e+1):
            n,d,q,p=params(v,k,j)
            assert p==2*v**3-2*v*v-(3*v*v+v+4)*j-2*j*j
            assert d>0 and t>=1 and c*c<=8*t*(d+2*t)
            assert (4*t+c)*(p-t*q)>2*d*k*j*(v+j)
            count+=1
    print("1A:",count,"excluded pairs below 1728. 1B/2A: rational majorants pass")
    # 2C. v>=64 use the separate crude estimates of Proof.md.
    assert hi**2<10 and 2*F(1,3)**3 < F(273,1000)**2
    L=1-F(2,64)-F(1,48)-F(2,48)-F(273,1000)
    assert L**3>F(9*10,16*27)
    count=0
    for v in range(16,64):
        k=2*v
        e=1
        while 27*e**3<=v**4:
            n,d,q,p=params(v,k,e)
            assert d>0 and 4*e<3*(v-1)**2
            lower=F(p,2)-v*sqrt_interval(2*d*e**3)[1]
            assert 256*lower**3>9*hi**2*d*k**3*(k-1)*v*v*e**3
            e+=1
            count+=1
    print("2C:",count,"excluded pairs below 64. Uniform tail estimate passes")

def necessary(v,k,n):
    e=n-v*v
    assert e>=0
    _,d,q,p=params(v,k,e)
    if d<=0:return
    assert e>0
    if p>0:
        z=d*k**3*(k-1)*(v+e)**2*e**3
        assert 8*p**3<=27*z and 32*p**3<=9*lo**2*z
    r=F(p,2)-k*sqrt_interval(F(d*e**3,2))[0]
    assert 256*r**3<=9*lo**2*d*k**3*(k-1)*v*v*e**3
    # full real T1 at test thresholds (remove radical by sign and squaring)
    for t in [F(1,3),1,2,4,8,F(p,3*q) if p>0 else 1]:
        z=p-t*q
        if z>0:
            y=2*d*k*e*(v+e)-4*t*z
            assert y>=0 and y*y>=8*t*(d+2*t)*z*z

def covers(rows,v):
    return all(len(set(zip(a,b)))==v*v for a,b in combinations(zip(*rows),2))

def inspect(rows,v):
    n,k=len(rows),len(rows[0])
    assert k>=2 and all(len(r)==k and set(r)<=set(range(v)) for r in rows)
    assert covers(rows,v)
    necessary(v,k,n)
    e=n-v*v
    d=k*(v-1)-n+1
    blocks=list(map(Counter,zip(*rows)))
    cells={(i,j):Counter((r[i],r[j]) for r in rows)
           for i,j in combinations(range(k),2)}
    for B in blocks:
        assert min(B.values())>=v and sum(y-v for y in B.values())==e
    for (i,j),C in cells.items():
        assert sum(y-1 for y in C.values())==e
        for (a,b),y in C.items():
            assert 1<=y<=1+min(blocks[i][a]-v,blocks[j][b]-v)
    H=0
    totals=Counter()
    for index,r in enumerate(rows):
        weights=[B[a]-v for a,B in zip(r,blocks)]
        h=sum(weights)
        H+=h
        matches=[sum(a==b for a,b in zip(r,s)) for m,s in enumerate(rows) if m!=index]
        ds={(i,j):C[r[i],r[j]]-1 for (i,j),C in cells.items()}
        assert sum(matches)==k*(v-1)+h
        assert 2*sum(ds.values())==sum(m*(m-1) for m in matches)>=2*(d+h)
        for t in {F(1,5),F(1,2),1,F(5,3),2,3,e+1}:
            A=2*sum(min(t,y) for y in ds.values())
            totals[t]+=A
            tails=[max(0,w-t) for w in weights]
            for (i,j),y in ds.items():
                z=max(0,y-t)
                assert z*z<=tails[i]*tails[j]
                assert 4*t*z<=weights[i]*weights[j]
            assert 4*t*(2*d+2*h-A)<=h*h
            if d>0 and A<2*d:
                z=2*d-A
                R=2*d*h-4*t*z
                assert R>=0 and R**2>=8*t*(d+2*t)*z**2
    assert H<=k*e*(v+e)
    assert all(s<=k*(k-1)*(1+t)*e for t,s in totals.items())

def arrays():
    # Exhaust all binary 5 by 4 arrays with first row zero (column flips).
    count=0
    for rest in product(list(product(range(2),repeat=4)),repeat=4):
        rows=((0,)*4,)+rest
        if covers(rows,2):
            inspect(rows,2)
            count+=1
    assert count
    # Pairwise intersecting antichain, columns are all triples containing 0 on 7 points.
    blocks=[(0,)+b for b in combinations(range(1,7),2)]
    rows=[tuple(int(i in B) for B in blocks) for i in range(7)]
    for repeats in (0,1,4,13):
        inspect(rows+[rows[0]]*repeats,2)
    # OA and damaged control.
    grid=[(i,j,(i+j)%5,(i+2*j)%5,(i+3*j)%5,(i+4*j)%5)
          for i,j in product(range(5),repeat=2)]
    inspect(grid,5)
    assert not covers(grid[1:]+[grid[1]],5)
    inspect([(0,0)]*2,1)
    print("Array tests:",count,"normalized binary arrays, 4 dense cases, OA, v=1, damaged control")

def archive(path):
    assert md5(Path(path).read_bytes()).hexdigest()=='495f62dd8009a7440c7618907de4c034'
    na=nt=0
    with zipfile.ZipFile(path) as Z:
        for name in Z.namelist():
            m=re.fullmatch(r'lb2-data/4_test_arrays/CA_(\d+)_2_(\d+)_(\d+).txt',name)
            if m:
                n,k,v=map(int,m.groups())
                rows=[tuple(map(int,line.split())) for line in Z.read(name).splitlines() if line.strip()]
                assert len(rows)==n and len(rows[0])==k
                inspect(rows,v)
                na+=1
        table=gzip.decompress(Z.read('lb2-data/7_theorem1_check/ca_table_2026-12-10.csv.gz'))
        for row in csv.DictReader(io.StringIO(table.decode())):
            v,k,n=map(int,(row['v'],row['k'],row['N']))
            if row['t']=='2' and k>=v+2:
                necessary(v,k,n)
                nt+=1
    assert (na,nt)==(9,3812)
    print("Smolen archive:",na,"arrays and",nt,"table sizes")

if __name__=='__main__':
    corollaries()
    arrays()
    if len(sys.argv)>1:archive(sys.argv[1])
    print('PASS')


