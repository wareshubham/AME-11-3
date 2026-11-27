"""Bounded local experiment runner with append-only event log."""
import argparse
import datetime
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import uuid

ROOT=Path(__file__).resolve().parent
def log(event):
    with (ROOT/"results/experiments.jsonl").open("a",encoding="utf-8") as f:
        f.write(json.dumps({"utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),**event})+"\n")

def run(script,args,timeout):
    ident=str(uuid.uuid4())
    path=ROOT/script
    cmd=[sys.executable,str(path),*args]
    log({"id":ident,"status":"started","command":cmd,"timeout_seconds":timeout,
         "script_sha256":hashlib.sha256(path.read_bytes()).hexdigest()})
    try:
        result=subprocess.run(cmd,cwd=ROOT,capture_output=True,text=True,timeout=timeout)
        log({"id":ident,"status":"finished" if result.returncode==0 else "failed",
             "returncode":result.returncode,"stdout":result.stdout,"stderr":result.stderr})
        print(result.stdout,end="")
        print(result.stderr,end="",file=sys.stderr)
        return result.returncode
    except subprocess.TimeoutExpired:
        log({"id":ident,"status":"timeout"})
        return 124

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--timeout",type=int,default=300)
    sub=p.add_subparsers(dest="action",required=True)
    sub.add_parser("next")
    sub.add_parser("baseline")
    e=sub.add_parser("evaluate")
    e.add_argument("candidate")
    a=p.parse_args()
    if a.timeout<=0: p.error("timeout must be positive")
    if a.action=="next":
        queue=json.loads((ROOT/"research_queue.json").read_text())
        print(json.dumps(next((x for x in sorted(queue,key=lambda x:x["priority"]) if x["status"]=="open"),None),indent=2))
        return 0
    if a.action=="baseline":
        return run("research/weight_enumerators/baseline.py",[],a.timeout)
    return run("evaluator/cli.py",[str(Path(a.candidate).resolve())],a.timeout)

if __name__=="__main__":
    sys.exit(main())
