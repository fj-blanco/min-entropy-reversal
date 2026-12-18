"""Reproduce the exact computations, Lean proof audit and linked manuscript."""
from collections import Counter
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
OUT = ROOT / "generated"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def run(*args, cwd=ROOT, echo=False):
    result = subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode or echo:
        print(result.stdout)
    result.check_returncode()
    return result.stdout


def table_checks(output):
    """Match the reported exact-comparison results to both printed tables."""
    doc = (ROOT / "main.tex").read_text()
    rows = re.findall(r"k=(\d+), ([+-]) L=(\d+), upper/epsilon=([\d.]+), lower/epsilon=([\d.]+)", output)
    require(len(rows) == 4, "Expected four output-length comparisons")
    numbers = {}
    for k, side, length, upper, lower in rows:
        context = "Preceding" if side == "+" else "Following"
        line = f"{k} & {context} & {length} & {upper} & {lower}"
        require(line in doc, f"Check the manuscript row {line}")
        numbers[k, side] = length
    for k in ("80", "160"):
        h = int(k) * 4 // 5
        line = f"{k}&2^{{-{h}}}&{numbers[k, '+']}&{numbers[k, '-']}"
        require(line in doc, f"Check the output-length theorem for k={k}")


def formal_checks():
    version = (LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    require(f"version {version}," in run("lean", "--version", cwd=LEAN),
            "Use the toolchain pinned in lean/lean-toolchain")
    source = (LEAN / "BlockGuessing.lean").read_text()
    require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b", source),
            "Unexpected trust boundary in the proof source")
    run("lake", "build", cwd=LEAN, echo=True)
    audit = run("lake", "env", "lean", "../generated/LinkAudit.lean", cwd=LEAN, echo=True)
    targets = re.findall(r"^#print axioms (\S+)", (OUT / "LinkAudit.lean").read_text(), re.M)
    require(len(targets) == len(re.findall(r"^(?:theorem|lemma) ", source, re.M)),
            "Some declarations are missing from the audit")
    require(f"all {len(targets)} theorems" in (ROOT / "main.tex").read_text(),
            "Update the audit count in the proof index")
    allowed = {"propext", "Quot.sound"}
    for name in targets:
        report = re.search("'" + re.escape(name) +
                           r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", audit)
        require(report, f"No axiom report for {name}")
        used = set((report[1] or "").split(", ")) - {""}
        require(used <= allowed, f"Unexpected axioms for {name}: {used - allowed}")
    require("sorryAx" not in audit, "An admitted proof was found")
    run("lake", "env", "leanchecker-paranoid", "BlockGuessing", cwd=LEAN)
    config = json.loads((LEAN / "nanoda.json").read_text())
    require(set(config["permitted_axioms"]) == allowed and config["unpermitted_axiom_hard_error"]
            and not config.get("unsafe_permit_all_axioms"), "Unexpected Nanoda trust settings")
    exported = subprocess.check_output(
        ["lake", "env", "leanexport", "BlockGuessing", "--", *targets], cwd=LEAN)
    checked = subprocess.run(["nanoda_bin", "nanoda.json"], input=exported, cwd=LEAN,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=True)
    report = checked.stdout.decode()
    require(re.search(r"Checked [1-9]\d* declarations with no errors", report), report)
    print(report)
    (OUT / "audit.txt").write_text(audit + "\nNanoda\n" + report)


def manuscript():
    doc = (ROOT / "main.tex").read_text()
    manifest = json.loads((ROOT / "proofs.json").read_text())
    links = json.loads((OUT / "lean-links.json").read_text())
    require(Counter(re.findall(r"\\LeanProof\{([^}]+)\}", doc)) == Counter(links.keys()),
            "Each proof needs exactly one pointer")
    require(set(links) <= set(re.findall(r"\\label\{([^}]+)\}", doc)), "Unknown paper label")
    with tempfile.TemporaryDirectory() as work:
        shutil.copyfile(ROOT / "main.tex", Path(work) / "main.tex")
        for _ in range(3):
            run("pdflatex", "-interaction=nonstopmode", "-halt-on-error", "main.tex", cwd=work)
        pdf = Path(work) / "main.pdf"
        log = (Path(work) / "main.log").read_text()
        require(not re.search("Warning|Overfull|Underfull", log), "Review TeX diagnostics")
        run("pdfdetach", "-savefile", "BlockGuessing.lean", "-o", str(Path(work) / "proof.lean"), str(pdf))
        require((Path(work) / "proof.lean").read_bytes() == (LEAN / "BlockGuessing.lean").read_bytes(),
                "The PDF source attachment differs from the checked module")
        dests = run("pdfinfo", "-dests", str(pdf))
        actions = run("mutool", "show", str(pdf), "grep")
        urls = run("pdfinfo", "-url", str(pdf))
        html = (OUT / "BlockGuessing.html").read_text()
        for key, link in links.items():
            require(f'id="L{link["line"]}"' in html, f"Missing HTML line for {key}")
            if manifest["commit"]:
                require(link["url"] in urls, f"Missing public URL for {key}")
            require(f'GoTo/D(proof.{key})' in actions, f"Missing pointer for {key}")
            require(f'GoTo/D(statement.{key})' in actions, f"Missing return link for {key}")
            for prefix in ("statement.", "proof."):
                require(f'"{prefix}{key}"' in dests, f"Missing destination for {key}")
        shutil.copyfile(pdf, ROOT / "main.pdf")
    print(f"Checked {len(links)} proof links, return links and the embedded module.")


if __name__ == "__main__":
    run(sys.executable, "scripts/lean_links.py", "proofs.json", "--check")
    table_checks(run(sys.executable, "verify.py", echo=True))
    formal_checks()
    manuscript()
