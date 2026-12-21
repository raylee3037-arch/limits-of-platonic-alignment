"""Shared positive-pair task on both grid worlds, computed from all events.

Input is a grid size, never a fitted encoder. Compress the positive-pair
kernel by aggregating conditional row frequencies at each observed label.
Recover all local optimum subspaces from these matrices. In a second pass
check joint rotation costs directly on the matched events.
"""
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

from pathlib import Path
import csv
import math
import time
import numpy as np


def close(x, y):
    np.testing.assert_allclose(x, y, rtol=2.e-10, atol=5.e-11)


def records(n):
    """Grid 3 x n for n = 3 or 9, with columns added digitwise over Z_3."""
    assert n in (3, 9)
    cells, degree = 3*n, n+2
    w = cells*degree
    def dest(edge):
        a, k = edge//degree, edge%degree
        r, c = a//n, a%n
        row = (r+np.where(k<n, 0, k-n+1)) % 3
        s = np.where(k<n, k, 0)
        col = (c+s)%3 + 3*((c//3+s//3)%3)
        return row*n+col
    b = dest(np.arange(w))
    u, v = np.indices((w,w), dtype=np.int64).reshape(2, -1)
    for a in range(0, w, 4):
        t = np.arange(a,min(a+4,w))[:,None]
        x, y = t//degree, b[t]
        z = b[y*degree+t%degree]
        r = np.broadcast_to(x//n,(len(t),w*w)).ravel()
        s = np.broadcast_to((v//degree)//n,(len(t),w*w)).ravel()
        shared = [x*w+u, y*w+v, z*w+(-u-v)%w]
        split = [(x*cells+b[v])*degree+u%degree,
                 ((u//degree)*cells+y)*degree+v%degree,
                 ((v//degree)*cells+b[u])*degree+t%degree]
        yield r,s,[[q.ravel() for q in world] for world in (shared,split)]


def solve(n):
    start = time.monotonic()
    degree, cells = n+2, 3*n
    w = degree*cells
    labels, states = cells*w, w**3
    basis = math.sqrt(2)*np.stack([np.cos(2*math.pi*np.arange(3)/3),
                                   np.sin(2*math.pi*np.arange(3)/3)],axis=1)
    # Integer counts are exact. Positive law = (3/4) K_R1 + (1/4) K_R3,
    # where K_R joins two world events uniformly on the same row.
    counts = np.zeros((2,3,2,labels,3),dtype=np.int64)
    for r,s,worlds in records(n):
        for a,world in enumerate(worlds):
            for i,lab in enumerate(world):
                for h,row in enumerate((r,s)):
                    counts[a,i,h] += np.bincount(3*lab+row,minlength=3*labels).reshape(-1,3)
    assert np.all(counts.sum(axis=-1)==states//labels)
    assert np.all(counts.sum(axis=-2)==states//3)
    means = (counts @ basis)/(states//labels)
    rho = (n-1)/(n+2)
    # Coefficients of normalized row contrasts in the two conditional means.
    # A change of winner in view 2 of the shared world at n=3 is a control.
    coeff = [[(1,0),(rho,1),(rho,0)],[(1,rho),(rho,0),(0,1)]]
    frames = np.empty((2,3,labels,2))
    eig = np.zeros((2,3,2))
    target = np.zeros((2,3))
    for a in range(2):
        for i in range(3):
            B,C = means[a,i]
            D = np.hstack([math.sqrt(.75)*B,.5*C])/math.sqrt(labels)
            U,sv,_ = np.linalg.svd(D,full_matrices=False)
            ab = coeff[a][i]
            pred = [.75*ab[0]**2,.25*ab[1]**2]
            close(sv**2,np.repeat(sorted(pred,reverse=True),2))
            eig[a,i] = sv[[0,2]]**2
            assert eig[a,i,0] > eig[a,i,1]+1.e-8
            F = U[:,:2]*math.sqrt(labels)
            # Orient using a polar factor. Reference comes from the first or
            # the third world row, whichever has greater overlap with F.
            mat = [F.T@M/labels for M in (B,C)]
            win = int(np.argmax([np.linalg.norm(m) for m in mat]))
            assert win == np.argmax(pred)
            L,_,V = np.linalg.svd(mat[win])
            F = F@L@V
            close(F.mean(axis=0),0.)
            close(F.T@F/labels,np.eye(2))
            close(F.T@B/labels,(ab[0] if win==0 else 0)*np.eye(2))
            target[a,i] = 2.-np.trace(F.T@B/labels)
            frames[a,i] = F

    cross = np.zeros((2,3,2,2))
    for _,_,worlds in records(n):
        for a,world in enumerate(worlds):
            f = [frames[a,i,lab] for i,lab in enumerate(world)]
            for i in range(3):
                cross[a,i] += f[i].T @ f[(i+1)%3]
    cross /= states
    rows = []
    for a,design in enumerate(("shared","separate")):
        edge = ([0,0,rho] if n==3 else [rho]*3) if not a else [rho,0,0]
        close(cross[a],np.array(edge)[:,None,None]*np.eye(2)[None,:,:])
        # Simultaneous chosen orientations attain the sum of individual
        # nuclear-norm upper bounds, certifying the optimum on these spaces.
        losses = 2.-np.trace(cross[a],axis1=1,axis2=2)
        close(losses,2.-np.linalg.svd(cross[a],compute_uv=False).sum(axis=1))
        for i in range(3):
            lam, runner_up = eig[a,i]
            rows.append([n,states,design,i+1,*[f"{x:.12f}" for x in
                         (lam,runner_up,lam-runner_up,target[a,i],losses[i],losses.mean())]])
        print(n,states,design,"min gap",round(np.min(eig[a,:,0]-eig[a,:,1]),8),
              "task pair cost",round(losses.mean(),9),flush=True)
    print("Exhaustive grid check in",round(time.monotonic()-start,2),"seconds.",flush=True)
    return rows


if __name__ == "__main__":
    data = solve(3)+solve(9)
    with Path(__file__).with_name("task.csv").open("w",encoding="utf-8",newline="") as f:
        out = csv.writer(f)
        out.writerow(["n","events","world","view","lambda_2","lambda_3","local_gap",
                      "target_mse","next_edge_mse","mean_pair_mse"])
        out.writerows(data)
    print("PASS  Shared row law, all local spectra, target and simultaneous rotation costs.")
