#!/usr/bin/env python3
"""Verify the paper’s Lean targets with Lean, leanchecker and Nanoda. Python 3.10+."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
CONFIG = HERE/"nanoda.json"
TARGETS = (HERE/"targets.txt").read_text(encoding="utf-8").splitlines()
LIBS = {'Autarkies': 62, 'Hitting': 69}
EXTRA = {'TheoremBBridge': ['LeanCoresBridge.theoremB_iff', 'LeanCoresBridge.detection_iff_theoremB'], 'MaximumSupport': ['LeanCoresBridge.detection_to_maximum_support']}
def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def check_axioms(out, expected):
    # The pinned Lean version emits one report line for each of our targets.
    seen = []
    for line in out.splitlines():
        m = re.fullmatch(r"'(.+)' depends on axioms: \[([^\]]*)\]", line)
        if m:
            used = {a.strip() for a in m[2].split(",")}
            require(used <= ALLOWED, f"Unexpected axioms for {m[1]}: {used-ALLOWED}")
            seen.append(m[1])
        elif m := re.fullmatch(r"'(.+)' does not depend on any axioms", line):
            seen.append(m[1])
        else:
            require("sorry" not in line and "error:" not in line and "depend" not in line,
                    f"Unexpected diagnostic: {line}")
    require(seen == expected, "Wrong or incomplete theorem list. Inspect the Lean output.")

def run(cmd, cwd, env):
    p = sp.run(cmd, cwd=cwd, env=env, stdout=sp.PIPE, stderr=sp.STDOUT,
               text=True, encoding="utf-8")
    if p.returncode:
        print(p.stdout, file=sys.stderr)
        p.check_returncode()
    return p.stdout

def check_kernel(cwd, env, lib, expected, modules):
    replay = run(["lake","env","leanchecker","-v",lib], cwd, env)
    actual = set(re.findall(r"^replaying (\S+)$", replay, re.M))
    require(actual == modules, f"Replay module mismatch: {actual ^ modules}")
    # Check both processes. In a plain shell pipeline a failed export can be missed.
    with sp.Popen(["lake","env","leanexport",lib,"--",*expected],
                  cwd=cwd, env=env, stdout=sp.PIPE) as export:
        try:
            nano = sp.run(["lake","env","nanoda_bin",str(CONFIG)], cwd=cwd, env=env,
                          stdin=export.stdout, stdout=sp.PIPE, stderr=sp.STDOUT,
                          text=True, encoding="utf-8")
        finally:
            export.stdout.close()
        code = export.wait()
    if code or nano.returncode:
        print(nano.stdout, file=sys.stderr)
        raise RuntimeError(f"leanexport exit {code}, nanoda exit {nano.returncode}")
    match = re.search(r"^Checked ([1-9][0-9]*) declarations with no errors$",nano.stdout,re.M)
    require(match is not None, nano.stdout)
    print(f"{lib} passed. {len(expected)} targets, {len(modules)} modules, "
          f"{match[1]} declarations in the exported dependency closure.", flush=True)

def validate(root, fetch):
    cfg = json.loads(CONFIG.read_text(encoding="utf-8"))
    require(set(cfg["permitted_axioms"]) == ALLOWED and cfg["unpermitted_axiom_hard_error"]
            and not cfg.get("unsafe_permit_all_axioms",False), "Invalid Nanoda policy.")
    require(len(TARGETS)==len(set(TARGETS))==sum(LIBS.values()), "Wrong target manifest.")
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS","2")
    env.pop("LEAN_PATH",None)
    for lib, count in LIBS.items():
        cwd = root/lib.lower()
        print(f"Checking {lib} ...",flush=True)
        expected = [t for t in TARGETS if t.startswith(lib+".")]
        require(len(expected)==count, f"Wrong target count for {lib}.")
        pin = json.loads((cwd/"lake-manifest.json").read_text(encoding="utf-8"))
        require([p["rev"] for p in pin["packages"] if p["name"]=="mathlib"]==[PIN],
                "Unexpected Mathlib revision.")
        require("version 4.35.0," in run(["lake","env","lean","--version"],cwd,env),
                "Unexpected Lean version.")
        if fetch:
            imports = sorted({s.split()[1] for f in (cwd/lib).glob("*.lean")
                              for s in f.read_text(encoding="utf-8").splitlines()
                              if s.startswith("import Mathlib.")})
            require(imports, "No Mathlib imports were found.")
            run(["lake","exe","cache","get",*imports],cwd,env)
        build = run(["lake","build"],cwd,env)
        require("declaration uses 'sorry'" not in build,"Build contains admitted proofs.")
        out = run(["lake","env","lean",lib+"/Audit.lean"],cwd,env)
        check_axioms(out, expected)
        modules = {lib} | {lib+"."+f.stem for f in (cwd/lib).glob("*.lean") if f.stem!="Audit"}
        check_kernel(cwd,env,lib,expected,modules)

    with tempfile.TemporaryDirectory() as tmp:
        env["LEAN_PATH"] = os.pathsep.join([str(root/l.lower()/".lake/build/lib/lean")
                                           for l in LIBS] + [tmp])
        for module, expected in EXTRA.items():
            print(f"Checking {module} ...",flush=True)
            out = run(["lake","env","lean","-R",str(root),"-o",str(Path(tmp)/(module+".olean")),
                       str(root/(module+".lean"))], cwd, env)
            check_axioms(out,expected)
            check_kernel(cwd,env,module,expected,{module})

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache",action="store_true",help="fetch the required Mathlib binary caches")
    args=parser.parse_args()
    try:
        validate(HERE,args.cache)
    except (OSError, RuntimeError, sp.SubprocessError, ValueError) as e:
        sys.exit(f"Verification failed. {e}")
    print(f"Passed {len(TARGETS)+sum(map(len,EXTRA.values()))} audit targets.")
