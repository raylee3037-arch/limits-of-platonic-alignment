"""Evaluate small matched finite-history laws. See README.md at the project root."""
import json
from pathlib import Path
from itertools import combinations
import sys
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from finite import identity_law, one_kernel, forecast, prob, pooled, worst_group, TOL


def evaluate(task):
    m=task["m"]
    p=prob(task["weights"])
    g=[prob(w) for w in task.get("groups",[p.tolist()])]
    if not g or any(len(w)!=len(p) for w in g):raise ValueError("invalid group")
    if len(task["ends"])<2:raise ValueError("need at least two ends")
    raw=[];families=[];events=[];names=[];details=[]
    for end in task["ends"]:
        x=np.asarray(end["events"])
        if x.shape!=p.shape:raise ValueError("one history index per event is required")
        if ("joint" in end)==("forecast" in end):raise ValueError("select exactly one native objective")
        if "joint" in end:
            oracle=fit=identity_law(end["joint"],m)
            dims=None
        else:
            spec=end["forecast"]
            oracle,fit,dims=forecast(spec["rho"],spec["current"],spec["actions"],
                spec["transition"],m)
        oracle.pieces(x)
        raw.append(oracle);families.append(fit);events.append(x);names.append(end["name"])
        details.append(dict(name=end["name"],pruning_dims=dims,attained=fit is not None,
            unique_evaluated_gram=None if fit is None else fit.frozen_kernel(x) is not None))
    data=dict(numerical_tolerance=TOL,ends=details,
              all_vanishing_excess_sequences_align=bool(one_kernel(raw,events)))
    if any(v is None for v in families):
        data["all_optima_align"]=None
        data["note"]="Some minimum is unattained. No assertion about tuples of exact optima."
        return data
    data["all_optima_align"]=bool(one_kernel(families,events))
    if data["all_optima_align"]:
        K=families[0].frozen_kernel(events[0])
        data["evaluated_rank"]=int(np.linalg.matrix_rank(K,tol=TOL))
        if "state" in task:
            z=np.asarray(task["state"])
            if z.shape!=p.shape:raise ValueError("state must have one scalar label per event")
            same=np.equal.outer(z,z)
            equal=np.abs(np.add.outer(np.diag(K),np.diag(K))-2*K)<=TOL
            data["depends_only_on_state"]=bool(equal[same].all())
            data["state_recoverable"]=bool(same[equal].all())
    edges=[]
    for i,j in combinations(range(len(families)),2):
        if not all(details[k]["unique_evaluated_gram"] for k in (i,j)):
            continue
        # A closure representative suffices here because each evaluated Gram is fixed
        # and each family has an actual minimizer. All returned costs are orbit invariant.
        F=families[i].subframe()[events[i]]
        G=families[j].subframe()[events[j]]
        edge=dict(ends=[names[i],names[j]],pooled=round(pooled(F,G,p)[0],12),
            separate_groups=[round(pooled(F,G,w)[0],12) for w in g])
        if m in (1,2):
            edge["one_rotation_worst_group"]=round(float(worst_group(F,G,g)[0]),12)
        edges.append(edge)
    data["pair_costs_only_for_fixed_grams"]=edges
    return data


if __name__=="__main__":
    if len(sys.argv)!=2:raise SystemExit("Use python -B examples/compare.py examples/learned.json")
    task=json.loads(Path(sys.argv[1]).read_text(encoding="utf8"))
    print(json.dumps(evaluate(task),ensure_ascii=False,indent=2))
