"""Exhaustive finite worlds. No fitting, simulated noise, or sampling.

Run with Python 3.10+, NumPy and SciPy. At n <= 7, independently compute
all pair singular values and the full joint block spectrum. The larger
examples certify the exact incidence pattern without forming dense matrices.
"""
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

from pathlib import Path
import math
import numpy as np
from scipy import sparse


def close(a, b):
    np.testing.assert_allclose(a, b, rtol=1e-10, atol=2e-11)


def world(n, coherent):
    """Produce labels 0..3n^2-1, and the two sector indices in each label."""
    assert n >= 5
    w = 3*n
    t, u, v = np.indices((w, w, w), dtype=np.int64).reshape(3, -1)
    if coherent:
        loc = [(t//3 + (t%3 == i)) % n for i in range(3)]
        aux = [u, v, (-u-v) % w]
        labels = [loc[i]*w+aux[i] for i in range(3)]
        return labels, [(x, x) for x in loc]
    src = [q//3 for q in (t, u, v)]
    step = [q%3-1 for q in (t, u, v)]
    dest = [(src[i]+step[i]) % n for i in range(3)]
    parts = [(src[i], dest[(i-1)%3]) for i in range(3)]
    labels = [(a*n+b)*3+step[(i+1)%3]+1 for i, (a,b) in enumerate(parts)]
    return labels, parts


def first_pair(n, idx, side, coherent):
    """Relabel a terminal for ONE comparison. 'side' selects the shared edge."""
    if coherent or side == 0:
        return idx
    return ((idx//3 % n)*n + idx//(3*n))*3 + idx%3


def verify(n, coherent):
    labels, parts = world(n, coherent)
    d, size = 3*n*n, 27*n**3
    degree = size//d
    r = (1+2*math.cos(2*math.pi/n))/3
    assert all(np.array_equal(np.bincount(x, minlength=d), np.full(d, degree)) for x in labels)
    assert all(len(x) == size for x in labels)
    blocks = [[None for _ in range(3)] for _ in range(3)]
    for i in range(3):
        j = (i+1)%3
        x, y = labels[i], labels[j]
        a, b = first_pair(n,x,0,coherent), first_pair(n,y,1,coherent)
        allowed = (b//(3*n)-a//(3*n)) % n
        assert np.isin(allowed, [0,1,n-1]).all()
        # All records project to distinct allowed pairs. Their count equals
        # the number d*(3*3n) of allowed pairs, so no allowed cell is absent.
        assert len(np.unique(a*d+b)) == size == d*9*n
        # Hence each complement determines the missing view. The nonnegative
        # square-root probability tensor has row Gram I_d / d at every cut.
        if n <= 7:
            T = sparse.csr_matrix((np.ones(size)/math.sqrt(size),
                                   (labels[(i+2)%3], x*d+y)), shape=(d,d*d))
            close((T@T.T).toarray(), np.eye(d)/d)
            M = np.zeros((d,d))
            M[x,y] = 1/degree
            sv = np.linalg.svd(M,compute_uv=False)
            pred = abs(1+2*np.cos(2*np.pi*np.arange(n)/n))/3
            close(sv,np.sort(np.pad(pred,(0,d-n)))[::-1])
            blocks[i][j] = M-1/d
            blocks[j][i] = blocks[i][j].T
            blocks[i][i] = np.eye(d)-1/d

    # At these sizes check the top eigenvalue of the actual full joint
    # covariance after removing the three local constants.
    lam = 1+(2 if coherent else 1)*r
    if n <= 7:
        eig = np.linalg.eigvalsh(np.block(blocks))
        close(eig[-2:], [lam,lam])
        close(3-eig[-1], (2-2*r) if coherent else (2-r))

    def basis(t):
        z = t*(2*math.pi/n)
        return np.stack([np.cos(z),np.sin(z)],axis=1)*math.sqrt(2)
    f = [basis(a) if coherent else (basis(a)+basis(b))/math.sqrt(2) for a,b in parts]
    h = sum(f)/math.sqrt(3*lam)
    cost, target = 3-lam, 2*(1-math.sqrt(lam/3))
    for z in f+[h]:
        close(z.mean(axis=0), 0)
        close((z.T@z)/size, np.eye(2))
    for i in range(3):
        g = f[i]-f[(i+1)%3]
        close((g.T@g)/size, cost*np.eye(2))
        u = f[i]-h
        close((u.T@u)/size, target*np.eye(2))
    return cost,target


def grid3(coherent):
    # The smallest grid, three rows and three columns, in the Lean family.
    n, q, deg, w = 3, 9, 5, 45
    t, u, v = np.indices((w, w, w), dtype=np.int64).reshape(3,-1)
    size = len(t)
    d = q*w
    delta = np.array([[0,0],[0,1],[0,2],[1,0],[2,0]])
    def step(a,j):
        return ((a//n+delta[j,0])%3)*n+(a%n+delta[j,1])%n
    if coherent:
        x = t//deg
        y = step(x,t%deg)
        z = step(y,t%deg)
        np.testing.assert_array_equal(step(z,t%deg),x)
        labels = [x*w+u,y*w+v,z*w+(-u-v)%w]
        parts = [(a,a) for a in (x,y,z)]
    else:
        a, k = [s//deg for s in (t,u,v)], [s%deg for s in (t,u,v)]
        b = [step(x,j) for x,j in zip(a,k)]
        parts = [(a[i],b[(i-1)%3]) for i in range(3)]
        labels = [(x*q+y)*deg+k[(i+1)%3] for i,(x,y) in enumerate(parts)]
    block = [[None for _ in range(3)] for _ in range(3)]
    for i in range(3):
        j = (i+1)%3
        a,b = labels[i],labels[j]
        assert np.unique(a*d+b).size == size
        assert np.all(np.bincount(a,minlength=d) == w*deg)
        active_x = a//w
        active_y = b//w if coherent else (b//deg)%q
        assert np.all((active_x//n == active_y//n) | (active_x%n == active_y%n))
        T = sparse.csr_matrix((np.ones(size)/math.sqrt(size),
                               (labels[(i+2)%3], a*d+b)), shape=(d,d*d))
        close((T@T.T).toarray(),np.eye(d)/d)
        M = np.zeros((d,d))
        M[a,b] = 1/(w*deg)
        close(np.linalg.svd(M,compute_uv=False),
              np.array([1]+[.4]*4+[.2]*4+[0]*(d-9)))
        block[i][j] = M-1/d
        block[j][i] = block[i][j].T
        block[i][i] = np.eye(d)-1/d
    expected = 1.2 if coherent else 1.6
    close(3-np.linalg.eigvalsh(np.block(block))[-2:], [expected]*2)
    def basis(a):
        arg = (2*math.pi/3)*(a//n)
        return math.sqrt(2)*np.stack([np.cos(arg),np.sin(arg)],axis=1)
    f = [basis(a) if coherent else (basis(a)+basis(b))/math.sqrt(2) for a,b in parts]
    for i in range(3):
        close(f[i].mean(axis=0), 0)
        close(f[i].T@f[i]/size, np.eye(2))
        z = f[i] - f[(i+1)%3]
        close(z.T@z/size, expected*np.eye(2))
    print("Grid 3x3",size,"states",d,"labels","coherent" if coherent else "triangle",
          "minimum",expected,flush=True)


def angular():
    # A fixed irrational angle. The diagonal formula is exact on each finite
    # trigonometric polynomial space; this quadrature verifies the entries.
    alpha = math.pi*(math.sqrt(5)-1)/2
    n = 1024
    theta = 2*math.pi*np.arange(n)/n
    def modes(phi):
        return math.sqrt(2)*np.polynomial.chebyshev.chebvander(np.cos(phi),144)[:,1:]
    f,g = modes(theta), modes(theta-alpha)
    close(f.T@f/n,np.eye(144))
    close(g.T@g/n,np.eye(144))
    rho = np.cos(alpha*np.arange(1,145))
    close(f.T@g/n,np.diag(rho))
    rows = ["max_degree,best_degree,mse"]
    for k in (1,2,3,5,8,13,21,34,55,89,144):
        best = int(np.argmax(abs(rho[:k])))
        loss = 2*(1-abs(rho[best]))
        rows.append(f"{k},{best+1},{loss:.12f}")
    (Path(__file__).parent/"modes.csv").write_text("\n".join(rows)+"\n",encoding="utf-8")


def main():
    grid3(True)
    grid3(False)
    angular()
    rows = ["n,states,labels,rho,pair,coherent,triangle,coherent_target,triangle_target"]
    for n in (5,7,12,16,32,52):
        r = (1+2*math.cos(2*math.pi/n))/3
        a, h = verify(n,True)
        b, g = verify(n,False)
        rows.append(f"{n},{27*n**3},{3*n*n},{r:.12f},{2*(1-r):.12f},"
                    f"{a:.12f},{b:.12f},{h:.12f},{g:.12f}")
        print(rows[-1],flush=True)
    (Path(__file__).parent/"worlds.csv").write_text("\n".join(rows)+"\n",encoding="utf-8")
    print("PASS  Exact incidence, all three cuts, both coordinates, both objectives.")
    print("Full matrix spectra independently checked at n = 5 and n = 7.")


if __name__ == "__main__":
    main()
