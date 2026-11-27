"""Necessary sector lengths for a pure AME state via binomial inversion."""
from math import comb
import json

def sectors(n=11,d=3):
    # Sum of purities of j-body marginals times d^j =
    # sum_{i<=j} binom(n-i,j-i) A_i. Purity equals d^-min(j,n-j).
    a=[]
    for j in range(n+1):
        rhs=comb(n,j)*d**(j-min(j,n-j))
        a.append(rhs-sum(comb(n-i,j-i)*a[i] for i in range(j)))
    return a

if __name__=="__main__":
    a=sectors()
    print(json.dumps({"sectors":a,"nonnegative":all(x>=0 for x in a),
                      "scope":"necessary sector-length positivity only"}))
