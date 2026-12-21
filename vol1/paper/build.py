"""Build main.pdf cleanly with pdflatex + bibtex and audit all warnings."""
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
BUILD = HERE / "build"
BUILD.mkdir(exist_ok=True)


def run(cmd: list[str], cwd: Path) -> str:
    proc = subprocess.run(cmd, cwd=str(cwd), capture_output=True)
    out = proc.stdout.decode("utf-8", errors="replace") + "\n" + proc.stderr.decode("utf-8", errors="replace")
    if proc.returncode != 0:
        print(out)
        sys.exit(proc.returncode)
    return out


def main() -> None:
    tex = HERE / "main.tex"
    for fn in ("refs.bib",):
        shutil.copy2(HERE / fn, BUILD / fn)

    pdflatex = [
        "pdflatex",
        "-interaction=nonstopmode",
        "-halt-on-error",
        "-output-directory=build",
        "main.tex",
    ]
    run(pdflatex, HERE)
    bib_out = run(["bibtex", "main"], BUILD)
    run(pdflatex, HERE)
    run(pdflatex, HERE)

    shutil.copy2(BUILD / "main.pdf", HERE / "main.pdf")

    log = (BUILD / "main.log").read_text(encoding="utf-8", errors="replace")
    bad = [
        line for line in log.splitlines()
        if any(k in line for k in ("Warning:", "Overfull \\hbox", "Underfull \\hbox", "Undefined", "multiply defined"))
    ]
    bib_bad = [line for line in bib_out.splitlines() if "Warning" in line or "error" in line.lower()]
    print("BIBTEX:", "Clean" if not bib_bad else "\n".join(bib_bad))
    print("LATEX WARNINGS:", len(bad))
    for line in bad:
        print("  ", line)
    if bad or bib_bad:
        sys.exit(1)
    print("SUCCESS: main.pdf compiled with 0 warnings.")


if __name__ == "__main__":
    main()
