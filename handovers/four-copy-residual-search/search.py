"""Generate violated rows of the common-law LP with one elastic residual."""
import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack


def proposal(rows, columns, nonnegative, active, seconds):
    matrix, rhs = rows
    base = matrix[active]
    result = linprog(np.r_[np.zeros(columns),1.], A_ub=hstack((base,-np.ones((len(active),1))),format="csr"),
                     b_ub=rhs[active], bounds=[(0,None)]*nonnegative+[(None,None)]*(columns-nonnegative)+[(0,None)],
                     method="highs-ds", options={"time_limit":seconds,"threads":1})
    return result


def control():
    rows = (csr_matrix([[-1.],[1.]]), np.array([-1.,0.]))
    result = proposal(rows,1,1,[0,1],5)
    if not result.success or abs(result.fun-0.5)>1e-8:
        raise ValueError("Elastic control failed")
    # Sum of the two original inequalities gives 0 <= -1.
    assert sum((Q(-1),Q(1)))==0 and sum((Q(-1),Q(0)))<0


def run(path):
    from four_copy_common_law import CommonLaw, reconstruct_dual
    model=CommonLaw()
    scales=np.asarray(model.column_scales)
    records=model.eq+model.ub
    ptr,indices,entries=[0],[],[]
    rhs,origin,normalizers=[],[],[]
    for i,(_,_,row,target) in enumerate(records):
        physical=[(j,float(c)*scales[j]) for j,c in row.items()]
        scale=max([abs(float(target)),*(abs(x) for _,x in physical)]) or 1.
        for sign in ((1,-1) if i<len(model.eq) else (1,)):
            indices.extend(j for j,_ in physical)
            entries.extend(sign*x/scale for _,x in physical)
            ptr.append(len(entries))
            origin.append((i,sign))
            normalizers.append(scale)
            rhs.append(sign*float(target)/scale)
    matrix=csr_matrix((entries,indices,ptr),shape=(len(rhs),len(scales)))
    rhs=np.asarray(rhs)
    # Seed with the largest violations at the zero vector. Tie-break by row index.
    active=list(map(int,np.argsort(rhs,kind="stable")[:128]))
    report={"status":"inconclusive","rounds":[]}
    for _ in range(12):
        result=proposal((matrix,rhs),len(scales),model.n,active,75)
        record={"active_rows":len(active),"solver_status":result.message}
        report["rounds"].append(record)
        if result.success:
            violation=matrix@result.x[:-1]-rhs
            record.update(proposal_residual=float(result.fun),max_original_scaled_violation=float(max(violation)))
            dual=np.zeros(len(records))
            for k,marginal in zip(active,result.ineqlin.marginals,strict=True):
                i,sign=origin[k]
                dual[i]+=sign*max(0.,-marginal)/normalizers[k]
            if result.fun>0:
                cert=reconstruct_dual(model,dual)
                if cert:
                    checked=model.certificate_check(list(map(Q,cert["equalities"])),list(map(Q,cert["inequalities"])))
                    report.update(status="candidate_exact_contradiction",certificate=cert,replay=checked)
            used=set(active)
            fresh=[int(k) for k in np.argsort(-violation,kind="stable")
                   if k not in used and violation[k]>result.fun+1e-10][:256]
        path.write_text(json.dumps(report)+"\n")
        if not result.success or "certificate" in report or not fresh:
            break
        active.extend(fresh)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output",type=Path)
    args=p.parse_args()
    control()
    if args.output:
        run(args.output)
