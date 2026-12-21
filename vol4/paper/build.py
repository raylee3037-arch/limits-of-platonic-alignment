"""Build Volume IV PDF with pdflatex + bibtex and audit warnings."""
import re, shutil, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
BUILD = HERE / "build"
BUILD.mkdir(exist_ok=True)

TEXBIN = Path(r"E:\TinyTeX\bin\windows")
PDFLATEX = str(TEXBIN / "pdflatex.exe") if (TEXBIN / "pdflatex.exe").is_file() else "pdflatex"
BIBTEX = str(TEXBIN / "bibtex.exe") if (TEXBIN / "bibtex.exe").is_file() else "bibtex"

def run(cmd, label):
    p = subprocess.run(cmd, cwd=HERE, capture_output=True)
    out = p.stdout.decode("utf-8", errors="replace") + p.stderr.decode("utf-8", errors="replace")
    if p.returncode != 0:
        print(f"FAILED [{label}] (exit {p.returncode}):")
        print(out[-3000:])
        sys.exit(p.returncode)
    return out

def main():
    # Generate figures if missing
    if not (HERE / "figures" / "fig_gait_active.pdf").is_file():
        subprocess.run([sys.executable, str(HERE / "figures.py")], check=True)

    run([PDFLATEX, "-interaction=nonstopmode", "-halt-on-error", "-output-directory=build", "main.tex"], "pass 1")
    bib_out = run([BIBTEX, "build/main"], "bibtex")
    bib_warns = [l for l in bib_out.splitlines() if "Warning--" in l or "error" in l.lower()]
    print("BIBTEX:", "Clean" if not bib_warns else "\n".join(bib_warns))
    run([PDFLATEX, "-interaction=nonstopmode", "-halt-on-error", "-output-directory=build", "main.tex"], "pass 2")
    run([PDFLATEX, "-interaction=nonstopmode", "-halt-on-error", "-output-directory=build", "main.tex"], "pass 3")

    log = (BUILD / "main.log").read_text(encoding="utf-8", errors="replace")
    warns = []
    for line in log.splitlines():
        if any(k in line for k in ("LaTeX Warning:", "Package hyperref Warning:", "Overfull \\hbox", "Underfull \\hbox", "Overfull \\vbox")):
            warns.append(line)
    print(f"LATEX WARNINGS: {len(warns)}")
    for w in warns:
        print("  ", w)
    m = re.search(r"Output written on .*?\((\d+) pages?", log)
    pages = m.group(1) if m else "?"
    shutil.copy2(BUILD / "main.pdf", HERE / "main.pdf")
    print(f"BUILT: {HERE / 'main.pdf'} ({pages} pages)")
    if warns or bib_warns:
        sys.exit(1)

if __name__ == "__main__":
    main()
