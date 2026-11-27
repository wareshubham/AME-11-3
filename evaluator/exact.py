"""Exact sparse verifier over Z[omega], omega^2+omega+1=0.
JSON: {"amplitudes":{"00000000000":[1,0], ...}}.
Amplitude (a,b) denotes a+b*omega. Overall normalization is implicit.
"""
import json
import sys
from itertools import combinations
from collections import defaultdict

def add(x,y): return (x[0]+y[0],x[1]+y[1])
def conj(x): return (x[0]-x[1],-x[1])
def mul(x,y):
    a,b=x; c,d=y
    return (a*c-b*d,a*d+b*c-b*d)

def verify(amplitudes,n=11,d=3):
    if n < 2 or d < 2 or d > 10:
        raise ValueError("Unsupported dimensions")
    for key,v in amplitudes.items():
        if len(key)!=n or any(c not in '0123456789'[:d] for c in key):
            raise ValueError("Invalid basis string")
        if len(v)!=2 or any(type(x) is not int for x in v):
            raise ValueError("Use integer coefficient pairs")
    amplitudes={key:tuple(v) for key,v in amplitudes.items() if tuple(v)!=(0,0)}
    norm=sum(mul(v,conj(v))[0] for v in amplitudes.values())
    if norm <= 0: raise ValueError("Zero state")
    k=n//2; m=d**k
    checked=0
    for s in combinations(range(n),k):
        t=tuple(i for i in range(n) if i not in s)
        groups=defaultdict(list)
        for key,v in amplitudes.items():
            groups[tuple(key[i] for i in t)].append((tuple(key[i] for i in s),v))
        gram=defaultdict(lambda:(0,0))
        for group in groups.values():
            for row,v in group:
                for col,w in group:
                    gram[row,col]=add(gram[row,col],mul(v,conj(w)))
        diag=0
        for (row,col),(a,b) in gram.items():
            if row==col:
                if (m*a,m*b)!=(norm,0):
                    return {"certified":False,"failed_cut":list(s)}
                diag+=1
            elif (a,b)!=(0,0):
                return {"certified":False,"failed_cut":list(s)}
        if diag!=m: return {"certified":False,"failed_cut":list(s)}
        checked+=1
    return {"certified":True,"cut_count":checked,"norm_squared":norm}

if __name__=="__main__":
    with open(sys.argv[1],encoding="utf-8") as f:
        print(json.dumps(verify(json.load(f)["amplitudes"])))
