"""Small finite-population reference routines for 010.

A computed equality always depends on a numerical tolerance. No generic solver
for the quantified rank constraint is claimed. Arrays store events in rows.
A supplied pair matrix is a joint probability table, not a transition matrix.
"""
from dataclasses import dataclass
from math import atan2, acos, hypot, pi
import numpy as np

TOL = 1e-9


def prob(p):
    p = np.asarray(p, float)
    if (p.ndim != 1 or not np.isfinite(p).all() or p.min(initial=1) < 0
            or abs(p.sum()-1) > 2e-11):
        raise ValueError("expected a probability vector")
    return p


def table(a):
    a = np.asarray(a, float)
    if a.ndim != 2 or a.shape[0] != a.shape[1]:
        raise ValueError("expected a square probability table")
    prob(a.ravel())
    return a


@dataclass
class Family:
    """Columns are actual native functions, with no evaluation whitening."""
    nu: np.ndarray
    spectrum: np.ndarray
    high: np.ndarray
    band: np.ndarray
    k: int
    cutoff: float
    tol: float = TOL

    @property
    def m(self):
        return self.high.shape[1]+self.k

    @property
    def r(self):
        return self.band.shape[1]

    def subframe(self, U=None):
        """A representative of a plane. U has k orthonormal columns in R^r."""
        if U is None:
            U = np.eye(self.r, self.k)
        U = np.asarray(U, float)
        if self.k > self.r or U.shape != (self.r,self.k) or not np.allclose(
                U.T@U, np.eye(self.k), rtol=0, atol=5e-9):
            raise ValueError("invalid cutoff frame")
        return np.column_stack((self.high, self.band@U))

    def pieces(self, events):
        e = np.asarray(events)
        if (e.ndim != 1 or e.dtype.kind not in "iu" or not len(e) or e.min() < 0
                or e.max() >= len(self.nu)):
            raise ValueError("missing or unsupported history index")
        return self.high[e], self.band[e]

    def frozen_kernel(self, events):
        """None denotes a variable kernel, including degenerate sparse cases."""
        H,D = self.pieces(events)
        if self.k < self.r and np.max(np.abs(D)) > self.tol:
            return None
        return H@H.T+(D@D.T if self.k == self.r else 0)

    def support(self, events, p, B):
        """Support of the evaluated Gram set with weights sqrt(p)."""
        H,D = self.pieces(events)
        p = prob(p)
        if len(p) != len(H) or B.shape != (len(p),len(p)) or not np.allclose(B,B.T):
            raise ValueError("wrong support dimensions or asymmetric test")
        S = B * np.sqrt(p)[:,None] * np.sqrt(p)[None,:]
        return float(np.trace(H.T@S@H)+np.linalg.eigvalsh(D.T@S@D)[-self.k:].sum())


def identity_law(pair, m, tol=TOL):
    pair = table(pair)
    n = len(pair)
    if not (isinstance(m, (int,np.integer)) and 1 <= m < n):
        raise ValueError("centered whitening is infeasible")
    J = (pair+pair.T)*0.5
    nu = J.sum(axis=1)
    if (nu <= 0).any():
        raise ValueError("remove unsupported histories and check deployment separately")
    s = np.sqrt(nu)
    C = np.linalg.qr(s[:,None],mode="complete")[0][:,1:]
    T = J / np.outer(s,s)
    vals,V = np.linalg.eigh(C.T@T@C)
    vals = vals[::-1]
    basis = (C@V[:,::-1])/s[:,None]
    alpha = vals[m-1]
    high = basis[:,vals>alpha+tol]
    band = basis[:,np.abs(vals-alpha)<=tol]
    return Family(nu,vals,high,band,m-high.shape[1],alpha,tol)


def one_kernel(families, events, tol=TOL):
    if len(families) != len(events) or len(families) < 2:
        raise ValueError("need matched views")
    if len({len(e) for e in events}) != 1 or len({f.m for f in families}) != 1:
        raise ValueError("event count and width must agree")
    kernels = [f.frozen_kernel(e) for f,e in zip(families,events)]
    if any(k is None for k in kernels):
        return False
    return all(np.max(abs(k-kernels[0])) <= tol for k in kernels[1:])


def forecast(rho, src, actions, K, m, tol=TOL):
    """Free predictor. One positive row per supported (current, action) pair.
    Returns the oracle family, its pruned closure (None if no optimum), and
    the dimensions through termination. Rows of K are distributions of futures.
    """
    rho = prob(rho)
    src = np.asarray(src)
    K = np.asarray(K,float)
    if (K.ndim != 2 or len(rho)!=len(src) or len(rho)!=len(actions) or len(K)!=len(rho)
        or (rho<=0).any() or src.dtype.kind not in "iu" or src.ndim!=1
        or src.max()>=K.shape[1] or src.min()<0
        or len(set(zip(src,actions)))!=len(src)):
        raise ValueError("invalid contexts, consolidate repeated pairs first")
    for row in K:
        prob(row)
    raw = identity_law(K.T@(rho[:,None]*K),m,tol)
    H,D = raw.high,raw.band
    V = np.column_stack((H,D))
    dims = [V.shape[1]]
    while True:
        rows = [K[a]-K[b] for a in range(len(rho)) for b in range(a)
                if actions[a]==actions[b] and np.linalg.norm(V[src[a]]-V[src[b]]) <= tol]
        if not rows:
            break
        M = np.array(rows)
        if H.size and np.max(abs(M@H))>tol:
            return raw,None,dims+["lost mandatory direction"]
        _,s,Vt = np.linalg.svd(M@D,full_matrices=True)
        cut = int(np.count_nonzero(s>tol))
        if not cut:
            break
        D = D@Vt[cut:].T
        V = np.column_stack((H,D))
        dims.append(V.shape[1])
        if D.shape[1]<raw.k:
            return raw,None,dims
    return raw,Family(raw.nu,raw.spectrum,H,D,raw.k,raw.cutoff,tol),dims


def matrix_data(F,G,p):
    F,G = np.asarray(F,float),np.asarray(G,float)
    p = prob(p)
    if F.shape!=G.shape or F.ndim!=2 or len(p)!=len(F) or not F.shape[1]:
        raise ValueError("expected equal, nonempty representation shapes")
    return p@(np.sum(F*F,axis=1)+np.sum(G*G,axis=1)), F.T@(p[:,None]*G)


def pooled(F,G,p):
    """Minimum per-coordinate MSE, R with F approximately G @ R.T."""
    a,C = matrix_data(F,G,p)
    U,s,Vh = np.linalg.svd(C)
    return float((a-2*s.sum())/C.shape[0]), U@Vh


def loss(pair,F):
    J = table(pair)
    return float(np.sum(J*np.sum((F[:,None,:]-F[None,:,:])**2,axis=-1))/F.shape[1])


def angles(cost, tol=2e-12):
    """Candidate extrema of max_g(c + a cos + b sin)."""
    yield 0.
    for i,(c,a,b) in enumerate(cost):
        if hypot(a,b)>tol:
            yield atan2(b,a)
            yield atan2(b,a)+pi
        for y,x,z in cost[:i]:
            r = hypot(a-x,b-z)
            if r>tol and abs(y-c) <= r+tol:
                h = atan2(b-z,a-x)
                q = acos(max(-1., min(1., (y-c)/r)))
                yield h+q
                yield h-q


def worst_group(F,G,groups):
    """Direct minimax over a single O(1) or O(2) alignment, fixed outputs."""
    m = np.shape(F)[1]
    data = [matrix_data(F,G,p) for p in groups]
    if not data:
        raise ValueError("at least one group")
    if m == 1:
        return min(((max(a-2*s*C[0,0] for a,C in data),np.array([[s]]))
                    for s in (1.,-1.)),key=lambda z:z[0])
    if m != 2:
        raise ValueError("this fixed-output routine is for widths one and two")
    best = (np.inf,None)
    for d in (1.,-1.):
        terms = np.array([(a/2,-C[0,0]-d*C[1,1],-C[1,0]+d*C[0,1]) for a,C in data])
        theta = np.array(list(angles(terms)))
        ev = terms@np.vstack((np.ones_like(theta),np.cos(theta),np.sin(theta)))
        j = np.argmin(ev.max(axis=0))
        c,s = np.cos(theta[j]),np.sin(theta[j])
        if ev[:,j].max() < best[0]:
            best = (float(ev[:,j].max()),np.array([[c,-d*s],[s,d*c]]))
    return best


def dual_witness(A,B,x,y,p,Z):
    """One lower witness for the worst pooled error. No optimality implied."""
    if A.m != B.m:
        raise ValueError("widths must agree")
    if Z.shape != (len(p),len(p)) or not np.allclose(Z,Z.T,rtol=0,atol=2e-10):
        raise ValueError("expected a symmetric matrix")
    np.linalg.cholesky(Z)
    I = np.eye(len(p))
    return (A.support(x,p,I-Z)+B.support(y,p,I-np.linalg.inv(Z)))/A.m
