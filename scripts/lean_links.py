#!/usr/bin/env python3
"""Build TeX, HTML and a Lean audit from a paper's curated proof map."""
import argparse
import hashlib
import html
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import quote


def git(*args):
    return subprocess.check_output(["git", *args])


def require(pattern, value):
    if not re.fullmatch(pattern, value):
        raise ValueError(f"Unexpected value {value!r} for {pattern}")
    return value


def declarations(source):
    """This paper uses simple names in non-nested namespaces."""
    namespace = ""
    names = {}
    for i, line in enumerate(source.splitlines(), 1):
        if line.startswith("namespace "):
            namespace = line.split()[1] + "."
        if line.startswith("end "):
            namespace = ""
        if m := re.match(r"^(?:theorem|lemma)\s+(\w+)", line):
            names[namespace + m[1]] = i
    return names


def refresh(data):
    if data["commit"] is not None:
        raise ValueError("Only refresh the local proof map before pinning a commit")
    source = Path("lean/BlockGuessing.lean").read_bytes()
    data["sha256"] = hashlib.sha256(source).hexdigest()
    names = declarations(source.decode())
    for entry in data["proofs"]:
        entry["line"] = names[entry["name"]]


def update_manuscript(tex, index, source, check):
    """Keep the standalone TeX source in sync with the audited module."""
    path = Path("main.tex")
    original = doc = path.read_text()
    blocks = [
        ("% BEGIN generated Lean links", "% END generated Lean links", "\n".join(tex) + "\n"),
        ("% BEGIN generated Lean index", "% END generated Lean index", "\n".join(index) + "\n"),
        (r"\begin{filecontents*}{\jobname-\LeanVersion.lean}", r"\end{filecontents*}", source),
    ]
    for start, end, content in blocks:
        if doc.count(start) != 1 or doc.count(end) != 1:
            raise ValueError(f"Check the inline block starting at {start}")
        first = doc.index(start + "\n") + len(start) + 1
        last = doc.index(end, first)
        doc = doc[:first] + content + doc[last:]
    if doc != original:
        if check:
            raise ValueError("Stale inline Lean material. Run python3 scripts/lean_links.py proofs.json")
        path.write_text(doc)


def generate(data, out, check=False):
    repo = require(r"[\w.-]+/[\w.-]+", data["repository"])
    rev = data["commit"]
    if rev is not None:
        require(r"[0-9a-f]{40}", rev)
    source = Path("lean/BlockGuessing.lean").read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    if digest != data["sha256"]:
        raise ValueError("Source digest mismatch. Review the changes before --refresh.")
    # A GitHub source archive has no history. Always check the digest above.
    if rev and Path(".git").exists():
        if source != git("show", f"{rev}:lean/BlockGuessing.lean"):
            raise ValueError("Lean source differs from the pinned revision")
    names = declarations(source.decode())
    index = []
    ident = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
    tex = [
        r"\DeclareRobustCommand{\LeanProof}[1]{%",
        r"\ifcsname leanlink@#1\endcsname\csname leanlink@#1\endcsname%",
        r"\else\PackageError{lean-links}{Unknown proof #1}{Check the proof map}\fi}",
    ]
    imports, audit, links = set(), [], {}
    for entry in data["proofs"]:
        key = require(r"[-a-zA-Z0-9:.]+", entry["label"])
        if key in links:
            raise ValueError(f"Duplicate proof key {key}")
        name = require(ident, entry["name"])
        module = require(ident, entry["module"])
        file = require(r"[A-Za-z0-9_./-]+\.lean", entry["file"])
        if Path(file).is_absolute() or ".." in Path(file).parts:
            raise ValueError(f"Expected repository-relative path {file}")
        if file != "lean/BlockGuessing.lean" or module != "BlockGuessing":
            raise ValueError("Unexpected module in this single-file project")
        line = entry["line"]
        lines = source.decode().splitlines()
        if names.get(name) != line or not 1 <= line <= len(lines):
            raise ValueError(f"Invalid line for {name}")
        # A location check only. Lean resolves the full name in the audit.
        forms = (name, name.rsplit(".", 1)[-1])
        if not any(re.search(r"\b(?:theorem|lemma)\s+" + re.escape(n) + r"(?=\s|[:({\[]|$)",
                             lines[line - 1]) for n in forms):
            raise ValueError(f"Check declaration {name} at {file}:{line}")
        url = (f"https://github.com/{repo}/blob/{rev}/{quote(file)}#L{line}"
               if rev else f"BlockGuessing.html#L{line}")
        scope = entry["scope"]
        if scope == "full":
            caption = r"Lean~\texttt{" + name.replace("_", r"\_") + "}"
            web = f"Lean <code>{html.escape(name)}</code>"
        elif scope == "partial":
            step = require(r"[A-Za-z0-9][A-Za-z0-9 ,.-]*", entry["step"])
            caption = web = "Lean for " + step
        else:
            raise ValueError(f"Unknown scope for {key}")
        link = r"\hyperlink{proof." + key
        tex.append(r"\expandafter\def\csname leanlink@" + key +
                   r"\endcsname{{\normalfont\footnotesize\hypertarget{statement." + key +
                   "}{}" + link + "}{\\mbox{" + caption + "}}}}")
        desc = require(r"[A-Za-z0-9 .,/()-]+", entry["description"])
        location = "line " + str(line)
        if rev:
            location = r"\href{" + url.replace("#", r"\#") + "}{" + location + "}"
        index.append(r"\LeanRow{" + key + "}{" + name + "}{" + location + "}{" + desc + "}")
        links[key] = {**entry, "url": url,
                      "html": f'<small>(<a href="{url}" title="{name}">{web}</a>)</small>'}
        imports.add("import " + module)
        audit.append("#check " + name)
    if not links:
        raise ValueError("Empty proof map")
    out.mkdir(parents=True, exist_ok=True)
    audit.extend("#print axioms " + name for name in names)
    tex.append(r"\newcommand{\LeanVersion}{" + digest[:12] + "}")
    update_manuscript(tex, index, source.decode(), check)
    rows = [f'<span id="L{i}"><a href="#L{i}">{i:4}</a>  {html.escape(line)}</span>'
            for i, line in enumerate(source.decode().splitlines(), 1)]
    nav = " · ".join(f'<a href="#L{e["line"]}">{e["name"]}</a>' for e in data["proofs"])
    (out / "BlockGuessing.html").write_text(
        '<!doctype html><meta charset="utf-8"><title>BlockGuessing.lean</title>'
        '<style>body{margin:2em;font:16px/1.6 system-ui}a{color:#075d74}'
        'span:target{background:#ffedab}span{scroll-margin:4em}pre{line-height:1.55}</style>'
        f'<h1>BlockGuessing.lean</h1><p>SHA-256 {digest}</p><nav>{nav}</nav><pre>'
        + "\n".join(rows) + '</pre>\n')
    (out / "lean-links.json").write_text(json.dumps(links, indent=2) + "\n")
    (out / "LinkAudit.lean").write_text("\n".join(sorted(imports) + [""] + audit) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("--out", type=Path, default=Path("generated"))
    parser.add_argument("--check", action="store_true", help="Check inline blocks without editing main.tex")
    parser.add_argument("--refresh", action="store_true", help="Update local source digest and lines")
    args = parser.parse_args()
    data = json.loads(args.manifest.read_text())
    if args.refresh:
        refresh(data)
        args.manifest.write_text(json.dumps(data, indent=2) + "\n")
    generate(data, args.out, args.check)
