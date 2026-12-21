"""Fresh source check of the entire dependency graph below Criterion.lean.
Only a prebuilt mathlib and its Lake dependencies are used from outside.
"""
import argparse
import os
import re
import shutil
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
OUT = ROOT / ".build" / "audit"
REV = "5ed2965256430c3649e86755f9576b54eca72435"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DECL = re.compile(r"^(?:@\[.*?\]\s*)?(?:theorem|lemma)\s+([^\s(:]+)", re.M)


def ordered_sources():
    paths = {}
    for folder in [ROOT, ROOT / "Prior"]:
        for q in folder.glob("*.lean"):
            if q.stem in paths:
                raise ValueError(f"Duplicated module {q.stem}")
            paths[q.stem] = q
    order = []
    active = set()

    def visit(key):
        if key in active:
            raise ValueError(f"Import cycle through {key}")
        if key in order:
            return
        active.add(key)
        for req in re.findall(r"^import (\S+)$", paths[key].read_text(encoding="utf-8"), re.M):
            if not req.startswith("Mathlib."):
                visit(req)
        active.remove(key)
        order.append(key)

    visit("Criterion")
    if set(paths) != set(order):
        raise ValueError(f"Sources outside graph {set(paths)-set(order)}")
    return [paths[name] for name in order]


def setup():
    default = ROOT / ".lake" / "packages"
    if not default.is_dir():
        default = Path("D:/Lean/dynamic_w_theory-lake/packages")
    packages = Path(os.environ.get("ORGANIZATION_PACKAGES", default))
    libs = sorted(q.resolve() for q in packages.glob("*/.lake/build/lib/lean") if q.is_dir())
    if not any((q / "Mathlib").is_dir() for q in libs):
        raise SystemExit("Expected built mathlib. See README.md and ORGANIZATION_PACKAGES.")
    head = packages / "mathlib/.git/HEAD"
    rev = "version unconfirmed"
    if head.is_file():
        rev = head.read_text().strip()
        if rev.startswith("ref: "):
            ref = head.parent / rev[5:]
            rev = ref.read_text().strip() if ref.is_file() else "version unconfirmed"
        if rev not in (REV, "version unconfirmed"):
            raise SystemExit("Unexpected mathlib revision " + rev)
    exe = (subprocess.check_output(["elan","which","lean"], cwd=ROOT, text=True).strip()
           if shutil.which("elan") else "lean")
    version = subprocess.check_output([exe, "--version"], text=True).strip()
    wanted = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    if ("version " + wanted + ",") not in version:
        raise SystemExit("Unexpected Lean version " + version)
    OUT.mkdir(parents=True,exist_ok=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [OUT,*libs])))
    return exe, env, [version, "mathlib " + rev]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--resume",action="store_true",
                        help="Trust previously audited, source-matched modules in this local build.")
    args = parser.parse_args()
    start = time.monotonic()
    deadline = start + 1200
    exe, env, report = setup()
    paths = ordered_sources()
    print(*report,sep="\n",flush=True)
    counts = {"Align": 0, "Blind": 0, "Approx": 0}
    modules = dict.fromkeys(counts, 0)
    old = ROOT/"verification.txt"
    oldtext = old.read_text(encoding="utf-8") if args.resume and old.is_file() else ""
    can_reuse = (args.resume and oldtext.startswith("\n".join(report)+"\n")
                 and "version unconfirmed" not in report[1])
    changed = set()
    reused = []
    report.extend(["Included Lean sources checked in dependency order.",
                   "Lean -j2 -DwarningAsError=true. All named theorems and lemmas audited.",
                   "Allowed core axioms: " + ", ".join(sorted(ALLOWED))])
    for index,path in enumerate(paths,1):
        key = path.stem
        ns = "Approx" if path.parent == ROOT else ("Blind" if key == "Cuts" else "Align")
        source = path.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern)\b",source):
            raise SystemExit("Unexpected proof escape in " + key)
        names = [ns+"."+n for n in DECL.findall(source)]
        if not names or len(names) != len(set(names)):
            raise SystemExit("Check declarations in " + key)
        counts[ns] += len(names)
        modules[ns] += 1
        target = OUT/path.name
        unit = source+"\n"+"".join("#print axioms "+n+"\n" for n in names)
        obj = OUT/(key+".olean")
        logfile = OUT/(key+".log")
        parents = set(re.findall(r"^import (\w+)$",source,re.M))
        reuse = (can_reuse and not (parents & changed)
                 and target.is_file() and obj.is_file() and logfile.is_file()
                 and target.read_text(encoding="utf-8")==unit
                 and target.stat().st_mtime_ns<=obj.stat().st_mtime_ns<=logfile.stat().st_mtime_ns
                 and all(q.stat().st_mtime_ns<=obj.stat().st_mtime_ns
                         for q in [OUT/(k+".olean") for k in parents])
                 and logfile.read_text(encoding="utf-8").strip() in oldtext)
        print(f"[{index:02}/{len(paths)}] {key} ({len(names)})"+(" source matched" if reuse else ""),
              flush=True)
        if reuse:
            log = logfile.read_text(encoding="utf-8")
            reused.append(key)
        else:
            changed.add(key)
            target.write_text(unit,encoding="utf-8")
            remain = deadline-time.monotonic()
            if remain <= 0:
                raise TimeoutError("20-minute audit deadline exceeded")
            result = subprocess.run([exe,"-j2","-DwarningAsError=true","-o",key+".olean",path.name],
                cwd=OUT,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                encoding="utf-8",errors="replace",timeout=min(150,remain))
            log = result.stdout
            logfile.write_text(log,encoding="utf-8")
            if result.returncode or "sorryAx" in log:
                raise SystemExit(log or str(result.returncode))
        deps = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log))
        deps.update({n:"" for n in re.findall(r"'([^']+)' does not depend on any axioms",log)})
        if set(names) != set(deps):
            raise SystemExit("Missing or extra dependency reports in "+key+"\n"+log)
        for name,used in deps.items():
            if set(re.findall(r"[\w.]+",used)) - ALLOWED:
                raise SystemExit("Check dependencies of "+name+": "+used)
        report.extend(["\n"+str(path.relative_to(ROOT).as_posix()),log.strip()])
    summary = (f"PASS: {counts['Approx']} new theorems/lemmas in {modules['Approx']} modules, "
               f"{counts['Align']+counts['Blind']} supporting theorems/lemmas in {modules['Align']+modules['Blind']} modules.")
    report.extend(["","Compiled from source in this pass: "+", ".join(sorted(changed))+"."])
    if reused:
        report.append("Already checked from the same sources: "+", ".join(reused)+".")
    report.extend([summary,""])
    (ROOT/"verification.txt").write_text("\n".join(report),encoding="utf-8")
    print(summary,flush=True)
    print(f"Checked in {time.monotonic()-start:.1f}s.")


if __name__ == "__main__":
    main()
