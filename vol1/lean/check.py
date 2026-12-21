"""Audit the manuscript's Lean theorems. Requires Python 3.10+ and built mathlib.
The single gate is linked to project 001. Source-only copies also work.
"""
from pathlib import Path
import argparse
import os
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent
REV = "5ed2965256430c3649e86755f9576b54eca72435"
MODULES = "Cuts Sharing Change Frames Margins Four Planar Separation Gate Splice".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
OUT = ROOT / ".build" / "checked"


def closure(folder, name):
    order = []
    def visit(module):
        if module in order:
            return
        source = (folder / (module + ".lean")).read_text(encoding="utf-8")
        for n in re.findall(r"^import (\w+)$", source, re.M):
            if n != "Mathlib":
                visit(n)
        order.append(module)
    visit(name)
    return order


def previous_binaries(folder, order):
    """001 stores the source plus its printed axiom queries next to each .olean."""
    cache = folder / ".build"
    for name in order:
        copied = cache / (name + ".lean")
        obj = copied.with_suffix(".olean")
        if not obj.is_file() or not copied.is_file():
            return False
        check = copied.read_text(encoding="utf-8").split("\n#print axioms ")[0].rstrip()
        if (folder / (name + ".lean")).read_text(encoding="utf-8").rstrip() != check:
            return False
        if obj.stat().st_mtime_ns < copied.stat().st_mtime_ns:
            return False
    return True


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--core", action="store_true", help="omit only Splice.lean and its 001 dependency")
    p.add_argument("--rebuild-prior", action="store_true", help="also compile 001's import closure from source")
    a = p.parse_args()
    requested = MODULES[:-1] if a.core else MODULES
    if {q.stem for q in ROOT.glob("*.lean")} != set(MODULES):
        raise SystemExit("Update MODULES for the current .lean files.")
    packages = Path(os.environ.get("ORGANIZATION_PACKAGES", "D:/Lean/dynamic_w_theory-lake/packages"))
    if not packages.exists():
        packages = ROOT / ".lake/packages"
    libs = sorted(q.resolve() for q in packages.glob("*/.lake/build/lib/lean") if q.is_dir())
    if not any((q / "Mathlib").is_dir() for q in libs):
        raise SystemExit("Set ORGANIZATION_PACKAGES to the directory of prebuilt mathlib and dependencies.")
    head = packages / "mathlib/.git/HEAD"
    if head.is_file():
        rev = head.read_text().strip()
        if rev.startswith("ref: "):
            ref = head.parent / rev[5:]
            rev = ref.read_text().strip() if ref.is_file() else "not checked"
        if rev not in (REV, "not checked"):
            raise SystemExit("Expected mathlib " + REV + ", got " + rev)
    else:
        rev = "not checked"
    lean = (subprocess.check_output(["elan", "which", "lean"], cwd=ROOT, text=True).strip()
            if shutil.which("elan") else "lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1] not in version:
        raise SystemExit("Unexpected Lean version " + version)
    OUT.mkdir(parents=True, exist_ok=True)
    report = [version, "mathlib " + rev]
    print(*report, sep="\n", flush=True)

    def compile_module(folder, name, extra, queries=""):
        src = folder / (name + ".lean")
        text = src.read_text(encoding="utf-8")
        target = OUT / src.name
        target.write_text(text + "\n" + queries, encoding="utf-8")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [OUT, *extra, *libs])))
        proc = subprocess.run([lean, "-j2", "-DwarningAsError=true", "-o", name+".olean", src.name],
                              cwd=OUT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              encoding="utf-8", errors="replace", timeout=300)
        (OUT / (name + ".log")).write_text(proc.stdout, encoding="utf-8")
        if proc.returncode or "sorryAx" in proc.stdout:
            raise SystemExit(proc.stdout or str(proc.returncode))
        return proc.stdout

    prior = ROOT / "prior"
    if not prior.is_dir():
        prior = ROOT.parent / "001_同一查询严格涨价"
    extra = []
    if not a.core:
        imports = closure(prior, "OneInterval")
        if not a.rebuild_prior and previous_binaries(prior, imports):
            extra = [prior / ".build"]
            report.append("001: using the source-matched OneInterval cache.")
        else:
            for n in imports:
                print("001 source:", n, flush=True)
                compile_module(prior, n, [])
            report.append("001: compiled OneInterval and its imports from source.")
        print(report[-1], flush=True)

    total = 0
    for name in requested:
        source = (ROOT / (name + ".lean")).read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern)\b", source):
            raise SystemExit("Unexpected proof escape in " + name)
        names = ["Blind." + n for n in re.findall(
            r"^(?:@\[.*?\]\s*)?(?:theorem|lemma)\s+([^\s(:]+)", source, re.M)]
        if not names:
            raise SystemExit("No theorems in " + name)
        total += len(names)
        if name == "Splice":
            names.append("Rise.half_gap")
        print("Checking", name, flush=True)
        log = compile_module(ROOT, name, extra, "".join("#print axioms "+n+"\n" for n in names))
        deps = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log))
        deps.update({n: "" for n in re.findall(r"'([^']+)' does not depend on any axioms", log)})
        for n in names:
            if n not in deps or set(re.findall(r"[\w.]+", deps[n])) - ALLOWED:
                raise SystemExit(f"Check dependencies of {n}: {deps.get(n)}")
        report.extend(["\n"+name+".lean", log.strip()])
    summary = f"PASS: {total} local theorems/lemmas across {len(requested)} modules."
    report.extend(["", summary, ""])
    print(summary)
    (ROOT / ("core-verification.txt" if a.core else "verification.txt")).write_text(
        "\n".join(report), encoding="utf-8")


if __name__ == "__main__":
    main()
