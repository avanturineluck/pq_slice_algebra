#!/usr/bin/env python3
"""Compile the living concept paper to standalone HTML with native MathML."""
# SPDX-License-Identifier: MIT-0

from __future__ import annotations

import argparse
from typing import NamedTuple
from pathlib import Path
from urllib.parse import unquote, urlsplit
import html
import html.parser
import re
import sys


REPO_ROOT = Path(__file__).resolve().parents[1]
REPOSITORY = "https://github.com/avanturineluck/pq_slice_algebra"
COMPANIONS = (
    "pq_slice_algebra.py",
    "lean/README.md",
    "docs/shrincs-concordance.md",
    "docs/commit-recursion-concordance.md",
    "docs/hermite-integer-concordance.md",
)
Outline = list[tuple[str, str, str]]
Attributes = list[tuple[str, str | None]]
ESC = html.escape
FORBIDDEN = re.compile(
    "|".join(
        re.escape(token)
        for token in (
            "/" + "home/",
            "Co-Authored-" + "By",
            "<" + "char" + ">",
        )
    ),
    re.I,
)


def require(condition: object, message: str) -> None:
    if not condition:
        raise ValueError(message)


def clean(text: str, label: str) -> None:
    match = FORBIDDEN.search(text)
    if match:
        raise ValueError(f"{label}: prohibited content at offset {match.start()}")


def tag(name: str, body: str, attrs: str = "") -> str:
    return f"<{name}{attrs}>{body}</{name}>"


SYMBOLS = {
    "le": "≤", "ge": "≥", "to": "→", "dots": "…", "ldots": "…",
    "Delta": "Δ", "Omega": "Ω", "delta": "δ", "ell": "ℓ", "kappa": "κ",
    "omega": "ω", "sigma": "σ", "tau": "τ", "xi": "ξ", "partial": "∂",
    "bot": "⊥", "boxplus": "⊞", "oplus": "⊕", "sqcup": "⊔", "cdot": "⋅",
    "cdots": "⋯", "in": "∈", "leq": "≤", "geq": "≥", "neq": "≠",
    "mapsto": "↦", "mid": "∣", "nmid": "∤", "subseteq": "⊆", "langle": "⟨",
    "rangle": "⟩", "lceil": "⌈", "rceil": "⌉", "sum": "∑", "times": "×",
}


class Formula:
    def __init__(self, source: str) -> None:
        self.source = source
        self.tokens = re.findall(r"\\text\{[^}]*\}|\\[A-Za-z]+|\\.|[0-9]+|[^\s]", source)
        self.pos = 0

    def peek(self) -> str:
        return self.tokens[self.pos] if self.pos < len(self.tokens) else ""

    def take(self, expected: str | None = None) -> str:
        token = self.peek()
        require(token and (expected is None or token == expected),
                f"expected {expected!r}, found {token!r} in {self.source}")
        self.pos += 1
        return token

    def argument(self) -> str:
        return self.atom()

    def row(self, stop: str = "") -> str:
        parts = []
        while self.peek() and self.peek() != stop:
            is_sum = self.peek() == r"\sum"
            base = self.atom()
            scripts = {}
            while self.peek() in ("_", "^"):
                key = self.take()
                require(key not in scripts, "duplicate script")
                scripts[key] = self.argument()
            if scripts:
                suffix = ("under" if "_" in scripts else "") + ("over" if "^" in scripts else "")
                if not is_sum:
                    suffix = suffix.replace("under", "sub").replace("over", "sup")
                base = tag("m" + suffix, base + scripts.get("_", "") + scripts.get("^", ""))
            parts.append(base)
        if stop:
            self.take(stop)
        require(parts, f"empty math group in {self.source}")
        return tag("mrow", "".join(parts))

    def atom(self) -> str:
        token = self.take()
        if token.startswith(r"\text{"):
            return tag("mtext", ESC(token[6:-1].replace(" ", "\u00a0")))
        if token == "{":
            return self.row("}")
        if token.isdigit():
            return tag("mn", token)
        if token.isalpha():
            return tag("mi", token)
        if token in ("+", "-", "=", "<", ">", "(", ")", "[", "]", ",", ".", "/", "|", ":"):
            return tag("mo", ESC("−" if token == "-" else token))
        if token in (r"\{", r"\}"):
            return tag("mo", token[1])
        if token == "\\ ":
            return '<mspace width="0.33em"></mspace>'
        require(token.startswith("\\"), f"unknown token {token!r} in {self.source}")
        name = token[1:]
        if name in SYMBOLS:
            return tag("mi" if name in "Delta Omega delta ell kappa omega sigma tau xi".split() else "mo",
                       SYMBOLS[name])
        if name in ("left", "right", "bigl", "bigr"):
            return self.atom()
        if name == "qquad":
            return '<mspace width="2em"></mspace>'
        if name in ("min", "max"):
            return tag("mi", name, ' mathvariant="normal"')
        if name == "frac":
            return tag("mfrac", self.argument() + self.argument())
        if name == "boxed":
            return tag("mrow", self.argument(), ' class="boxed"')
        if name == "widehat":
            return tag("mover", self.argument() + "<mo>^</mo>", ' accent="true"')
        if name == "xrightarrow":
            return tag("mover", '<mo stretchy="true">→</mo>' + self.argument())
        if name in ("mathbb", "mathcal"):
            grouped = self.peek() == "{"
            if grouped:
                self.take()
            letter = self.take()
            if grouped:
                self.take("}")
            require(re.fullmatch("[A-Z]", letter), "unsupported alphabet operand")
            alphabet = ("𝔸𝔹ℂ𝔻𝔼𝔽𝔾ℍ𝕀𝕁𝕂𝕃𝕄ℕ𝕆ℙℚℝ𝕊𝕋𝕌𝕍𝕎𝕏𝕐ℤ" if name == "mathbb"
                        else "𝒜ℬ𝒞𝒟ℰℱ𝒢ℋℐ𝒥𝒦ℒℳ𝒩𝒪𝒫𝒬ℛ𝒮𝒯𝒰𝒱𝒲𝒳𝒴𝒵")
            return tag("mi", alphabet[ord(letter) - 65])
        if name in ("mathrm", "mathsf", "operatorname"):
            self.take("{")
            words = []
            while self.peek() != "}":
                words.append(self.take())
            self.take("}")
            value = ESC("".join(words))
            font = "sans-serif" if name == "mathsf" else "normal"
            return tag("mi", value, f' mathvariant="{font}"')
        if name == "begin":
            for item in ("{", "c", "a", "s", "e", "s", "}"):
                self.take(item)
            rows = []
            while True:
                left = self.row("&")
                right = self.row(r"\\" if r"\\" in self.tokens[self.pos:] else r"\end")
                rows.append(tag("mtr", tag("mtd", left) + tag("mtd", right)))
                if self.tokens[self.pos - 1] == r"\end":
                    break
            for item in ("{", "c", "a", "s", "e", "s", "}"):
                self.take(item)
            return '<mrow><mo stretchy="true">{</mo>' + tag("mtable", "".join(rows), ' columnalign="left left"') + "</mrow>"
        raise ValueError(f"unknown command {name} in {self.source}")


def mathml(source: str, display: bool = False) -> str:
    parser = Formula(source)
    body = parser.row()
    require(not parser.peek(), "unconsumed math")
    mode = "block" if display else "inline"
    return tag("math", body, f' xmlns="http://www.w3.org/1998/Math/MathML" display="{mode}"')


def check_href(href: str) -> None:
    require(href and not re.search(r"[\x00-\x20\x7f\\]", href), "invalid link")
    if href.startswith("#"):
        require(len(href) > 1, "empty fragment")
    elif href.startswith("https://"):
        require(urlsplit(href).hostname, "missing HTTPS host")
    else:
        path = unquote(href)
        require(not path.startswith(("/", "?")) and
                ".." not in urlsplit(path).path.split("/"),
                "unsafe relative path")
        require(not re.search(r"[:\\\x00-\x1f\x7f]", path), "unsafe relative link")


INLINE = re.compile(r"`([^`]+)`|\\\((.+?)\\\)|\[([^\]\n]+)\]\(((?:[^()\n]|\([^()\n]*\))*)\)|\*\*(.+?)\*\*|\*([^*]+)\*")


def inline(text: str) -> str:
    parts = []
    end = 0
    for match in INLINE.finditer(text):
        plain = text[end:match.start()]
        require("`" not in plain and "*" not in plain, f"unparsed markup: {plain}")
        require("](" not in plain, "malformed Markdown link")
        parts.append(ESC(plain))
        code, formula, label, href, bold, italic = match.groups()
        if code is not None:
            parts.append(tag("code", ESC(code)))
        elif formula is not None:
            parts.append(mathml(formula))
        elif label is not None:
            check_href(href)
            parts.append(tag("a", ESC(label), f' href="{ESC(href)}"'))
        else:
            parts.append(tag("strong" if bold else "em", inline(bold or italic)))
        end = match.end()
    tail = text[end:]
    require("](" not in tail, "malformed Markdown link")
    require("`" not in tail and "*" not in tail, f"unparsed markup: {tail}")
    parts.append(ESC(tail))
    return "".join(parts)


HEADING = re.compile(r"^(#{1,6}) (.+)$")
ITEM = re.compile(r"^(-|[0-9]+\.) (.+)$")


def headings(md: str) -> Outline:
    seen = set()
    result = []
    fenced = False
    for line in md.splitlines():
        if line.startswith("```"):
            fenced = not fenced
            continue
        if fenced:
            continue
        match = HEADING.fullmatch(line)
        if match:
            marks, title = match.groups()
            label = INLINE.sub(lambda match: match[3] or match[0], title).replace("`", "")
            root = re.sub(r"[^\w]+", "-", label.lower()).strip("-") or "section"
            slug = root
            number = 1
            while slug in seen:
                number += 1
                slug = f"{root}-{number}"
            seen.add(slug)
            result.append(("h" + str(len(marks)), slug, label))
    return result


def render(md: str, outline: Outline) -> str:
    lines = md.splitlines()
    require(all(line == line.rstrip() for line in lines), "trailing whitespace")
    result = []
    current = iter(outline)
    i = 0
    while i < len(lines):
        line = lines[i]
        i += 1
        if not line:
            continue
        heading = HEADING.fullmatch(line)
        if heading:
            level, slug, label = next(current)
            result.append(tag(level, inline(heading[2]), f' id="{ESC(slug)}"'))
        elif line == r"\[":
            end = lines.index(r"\]", i)
            result.append(tag("div", mathml("\n".join(lines[i:end]), True), ' class="equation"'))
            i = end + 1
        elif line.startswith("```"):
            end = lines.index("```", i)
            result.append(tag("pre", tag("code", ESC("\n".join(lines[i:end])))))
            i = end + 1
        elif line.startswith("|"):
            rows = []
            while True:
                require(line.endswith("|"), "incomplete table row")
                rows.append([cell.strip() for cell in line[1:-1].split("|")])
                if i == len(lines) or not lines[i].startswith("|"):
                    break
                line = lines[i]
                i += 1
            require(len(rows) >= 3 and all(len(row) == len(rows[0]) for row in rows),
                    f"ragged table near {i}")
            require(all(re.fullmatch(r":?-{3,}:?", cell) for cell in rows[1]),
                    f"bad table separator near {i}")

            def table_row(row: list[str], kind: str) -> str:
                cells = []
                for value, rule in zip(row, rows[1], strict=True):
                    align = "center" if rule.startswith(":") and rule.endswith(":") else (
                        "right" if rule.endswith(":") else "left")
                    cells.append(tag(kind, inline(value), f' class="{align}"'))
                return tag("tr", "".join(cells))

            head = tag("thead", table_row(rows[0], "th"))
            body = tag("tbody", "".join(table_row(row, "td") for row in rows[2:]))
            result.append(tag("div", tag("table", head + body), ' class="scroll"'))
        elif ITEM.fullmatch(line):
            ordered = line[0].isdigit()
            entries: list[str] = []
            while True:
                match = ITEM.fullmatch(line)
                if match is None:
                    raise ValueError("invalid list item")
                require(match[1][0].isdigit() == ordered, "mixed list")
                if ordered:
                    require(int(match[1][:-1]) == len(entries) + 1, "list sequence")
                entries.append(tag("li", inline(match[2])))
                if i == len(lines) or not ITEM.fullmatch(lines[i]):
                    break
                line = lines[i]
                i += 1
            result.append(tag("ol" if ordered else "ul", "".join(entries)))
        else:
            require(not line.startswith((" ", "\t", "#", "\\]", ">")), f"bad block at {i}")
            result.append(tag("p", inline(line)))
        require(i == len(lines) or not lines[i], f"wrapped Markdown block at {i}")
    return "\n".join(result)


STYLE = """
:root{color-scheme:light;--bg:#faf8f2;--ink:#202c30;--muted:#526268;--rule:#cbd1ca;
--panel:#f0f1e9;--accent:#00685e;--mark:#daeae2}
:root[data-theme=dark]{color-scheme:dark;--bg:#111c21;--ink:#e6e8df;--muted:#a8b9bc;
--rule:#38484d;--panel:#1a292f;--accent:#83d9bc;--mark:#203e39}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--ink);font:1.15rem/1.72 Georgia,serif}
header,nav,summary,table,footer,button,input,.map{font: .92rem/1.5 system-ui,sans-serif}
header{display:flex;align-items:center;gap:1rem;flex-wrap:wrap;padding:1rem 4vw;
border-bottom:1px solid var(--rule);color:var(--muted)}
header strong{color:var(--accent);letter-spacing:.04em}
button,input{color:var(--ink);background:var(--bg);border:1px solid var(--rule);
border-radius:.4rem;padding:.45rem .7rem}
button{margin-left:auto;cursor:pointer}
.layout{display:grid;grid-template-columns: minmax(15rem,19rem) minmax(0,47rem);
gap:clamp(2rem,6vw,7rem);max-width:83rem;margin:auto;padding:2rem 4vw 6rem}
nav{position:sticky;top:1rem;max-height:calc(100vh - 2rem);overflow:auto;
padding-right:.8rem;scrollbar-width:thin}
nav input{width:100%;margin:.5rem 0 1rem}
nav a{display:block;color:var(--muted);text-decoration:none;padding:.32rem .55rem;
border-left:2px solid var(--rule);overflow-wrap:anywhere}
nav a[hidden]{display:none}
nav a.h2{font-weight:650;margin-top:.35rem;color:var(--ink)}
nav a.h3{padding-left:1.2rem;font-size:.84rem}
nav a:hover,nav a[aria-current]{background:var(--mark);border-color:var(--accent);color:var(--accent)}
main{min-width:0;overflow-wrap:anywhere}
h1,h2,h3{line-height:1.18;scroll-margin-top:1.5rem;text-wrap:balance}
h1{font-size:clamp(2.6rem,5.5vw,4.7rem);letter-spacing:-.04em;margin:.4em 0}
h2{font-size:2rem;margin:2.5em 0 .7em;border-top:1px solid var(--rule);padding-top:.75em}
h2:first-of-type{font:1.1rem system-ui,sans-serif;border:0;margin:1rem 0}
h3{font-size:1.38rem;margin:2em 0 .6em;color:var(--accent)}
p{margin:1em 0}li{margin:.4em 0}
code{font: .86em/1.5 ui-monospace,monospace;background:var(--panel);padding:.1em .23em}
pre,.scroll,.equation{overflow:auto;max-width:100%;margin:1.5rem 0}
pre{padding:1rem;background:var(--panel);font-size:.92rem}
pre code{padding:0;overflow-wrap:normal}
table{width:100%;border-collapse:collapse;font-variant-numeric:tabular-nums}
td,th{padding:.65rem;border-bottom:1px solid var(--rule);vertical-align:top}
th{background:var(--panel)}.left{text-align:left}.right{text-align:right}.center{text-align:center}
math{font-size:1.06em}math[display=block]{width:max-content;margin:.6em auto}
.boxed{border:1px solid currentColor;padding:.25em}
details{border:1px solid var(--rule);border-radius:.5rem;padding:.85rem 1rem;margin:.75rem 0}
summary{cursor:pointer;color:var(--accent);font-weight:650}
details p{font-size:1rem}.map{padding-left:1.4rem}
footer{border-top:1px solid var(--rule);margin-top:4rem;padding-top:1rem;color:var(--muted)}
@media(max-width:850px){.layout{display:block;padding:1rem 5vw}nav{position:static;
max-height:15rem;border-bottom:1px solid var(--rule);margin-bottom:2rem}body{font-size:1.05rem}}
@media print{ :root,:root[data-theme=dark]{--bg:white;--ink:black;--muted:#333;--accent:black;
--rule:#aaa;--panel:white;color-scheme:light}nav,button{display:none}.layout{display:block;
padding:0;max-width:none}body{font-size:10.5pt}h1,h2,h3,summary{break-after:avoid}
table,pre,.equation{break-inside:avoid;overflow:visible;font-size:9pt}details>*{display:block}
header{padding:0 0 1em}pre{white-space:pre-wrap}}
"""

SCRIPT = """
const root=document.documentElement;
const toggle=document.getElementById('theme');
function theme(value){
  root.dataset.theme=value;
  toggle.textContent=value==='dark'?'Light theme':'Dark theme';
}
let initial=matchMedia('(prefers-color-scheme: dark)').matches?'dark':'light';
try{initial=localStorage.getItem('slice-theme')||initial}catch(e){}
theme(initial);
toggle.onclick=()=>{
  theme(root.dataset.theme==='dark'?'light':'dark');
  try{localStorage.setItem('slice-theme',root.dataset.theme)}catch(e){}
};
const links=Array.from(document.querySelectorAll('nav a'));
const sections=links.map(a=>document.getElementById(decodeURIComponent(a.hash.slice(1))));
const filter=document.getElementById('filter');
filter.oninput=()=>{
  const q=filter.value.trim().toLowerCase();
  links.forEach(a=>{a.hidden=!a.textContent.toLowerCase().includes(q)});
};
let active;
function highlight(){
  let idx=0;
  sections.forEach((s,i)=>{if(s && s.getBoundingClientRect().top<=90)idx=i});
  if(active===links[idx])return;
  if(active)active.removeAttribute('aria-current');
  active=links[idx];
  active.setAttribute('aria-current','location');
  const nav=active.parentElement;
  if(getComputedStyle(nav).position==='sticky' && !filter.value){
    const rect=active.getBoundingClientRect(), box=nav.getBoundingClientRect();
    if(rect.top<box.top+65 || rect.bottom>box.bottom)
      nav.scrollTop+=rect.top-box.top-nav.clientHeight/3;
  }
}
addEventListener('scroll',highlight,{passive:true});
addEventListener('resize',highlight);
highlight();
let closed=[];
addEventListener('beforeprint',()=>{
  closed=Array.from(document.querySelectorAll('details:not([open])'));
  closed.forEach(d=>{d.open=true});
});
addEventListener('afterprint',()=>closed.forEach(d=>{d.open=false}));
"""

ACTS = [
    ("0", "75–4643", "Frames, fibers, fields, proof engine and exposure analysis"),
    ("I", "4644–4828", "Byte framing and reference comparison"),
    ("II", "4829–5011", "Typed merge and wire projection"),
    ("III", "5012–5205", "Mixed-height cuts and exposure"),
    ("IV", "5206–5284", "One-time chains and antichains"),
    ("V", "5285–5362", "Authentication paths and tree topology"),
    ("VI", "5363–5458", "Overlapping openings and hypertree lifetime"),
    ("VII", "5459–5746", "Detached witnesses and quorum vaults"),
    ("VIII", "5747–5903", "Watch-only policies and root pools"),
    ("IX", "5904–6232", "Nested cosets and reserve arithmetic"),
    ("X", "6233–6701", "Capabilities, constraints and opening sizes"),
    ("XI", "6702–7025", "Threshold shares and encapsulation"),
    ("XII", "7026–7581", "Combined verification and ciphertexts"),
    ("XIII", "7582–7683", "Scalar exposure and nonce reuse"),
]

LICENSE = """Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the "Software"), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE."""

CSP = "default-src 'none'; style-src 'unsafe-inline'; script-src 'unsafe-inline'; img-src data:;"


class RepoMetrics(NamedTuple):
    total_lines: int = 7683
    verified_laws: int = 80
    lean_theorems: int = 36
    acts: list[tuple[str, str, str]] = ACTS


def repo_metrics(repo_root: Path | None = REPO_ROOT) -> RepoMetrics:
    metrics = RepoMetrics()
    if repo_root is None:
        return metrics

    source = repo_root / "pq_slice_algebra.py"
    if source.is_file():
        lines = source.read_text(encoding="utf-8").splitlines()
        starts: dict[str, int] = {}
        in_bridge = False
        laws = 0
        for number, line in enumerate(lines, 1):
            heading = re.match(r"^# Act (0|I|II|III|IV|V|VI|VII|VIII|IX|X|XI|XII|XIII) —", line)
            if heading:
                starts.setdefault(heading[1], number)
            if line.startswith("def "):
                in_bridge = line.startswith("def _run_optional_shrincs_bridge(")
            if not in_bridge and re.match(r"^\s*verify_law\(", line):
                laws += 1

        acts = ACTS
        if all(act in starts for act, _, _ in ACTS):
            ends = [starts[act] - 1 for act, _, _ in ACTS[1:]] + [len(lines)]
            acts = [(act, f"{starts[act]}–{end}", topic)
                    for (act, _, topic), end in zip(ACTS, ends)]
        metrics = metrics._replace(total_lines=len(lines), verified_laws=laws, acts=acts)

    library = repo_root / "lean" / "PqSliceAlgebra"
    if library.is_dir():
        theorems = sum(1 for path in library.glob("*.lean")
                       for line in path.read_text(encoding="utf-8").splitlines()
                       if re.match(r"^theorem\s+", line))
        metrics = metrics._replace(lean_theorems=theorems)
    return metrics


def repository_sections(repo_root: Path) -> tuple[str, str]:
    metrics = repo_metrics(repo_root)
    summary = (f"{metrics.total_lines:,} lines · {metrics.verified_laws} verified laws · "
               f"{metrics.lean_theorems} Lean 4 theorems")
    header = f'<a href="{REPOSITORY}">pq_slice_algebra</a>\n<span>{summary}</span>'
    acts = "".join(tag("li", f"<strong>Act {act}</strong> · {span} · {topic}")
                   for act, span, topic in metrics.acts)
    companions = "".join(tag("li", tag("a", path, f' href="{REPOSITORY}/blob/main/{path}"'))
                         for path in COMPANIONS)
    maps = f"""<details><summary>Reference Orientation (Acts 0–XIII Map)</summary>
<p>Line ranges refer to <code>pq_slice_algebra.py</code>. Inline and displayed formulas use native MathML.</p>
<ul class="map">{acts}</ul></details>
<details><summary>Repository Companion Map</summary>
<ul>{companions}</ul></details>
"""
    return header, maps


def document(md: str, outline: Outline, repo_root: Path | None = REPO_ROOT) -> str:
    header, maps = repository_sections(repo_root) if repo_root is not None else ("", "")
    article = render(md, outline)
    nav = "".join(tag("a", ESC(label), f' class="{level}" href="#{slug}"')
                  for level, slug, label in outline)
    license_text = "".join(tag("p", ESC(p)) for p in LICENSE.split("\n\n"))
    return f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="{CSP}">
<title>{ESC(outline[0][2])}</title><style>{STYLE}</style></head>
<body><header><strong>SPDX-License-Identifier: MIT-0</strong>
{header}<button id="theme" type="button">Dark theme</button></header>
<div class="layout"><nav aria-label="Table of contents">
<label for="filter">Table of contents</label>
<input id="filter" type="search" placeholder="Filter sections">{nav}</nav>
<main>{maps}<article>{article}</article><footer><strong>MIT No Attribution (MIT-0)</strong>{license_text}</footer>
</main></div><script>{SCRIPT}</script></body></html>
"""


class Validator(html.parser.HTMLParser):
    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.stack: list[str] = []
        self.ids: set[str] = set()
        self.links: list[str] = []
        self.targets: list[str] = []
        self.headings: list[list[str]] = []
        self.fragments: list[str] = []
        self.math_count = 0
        self.has_policy = False

    def handle_starttag(self, name: str, attrs: Attributes) -> None:
        values = dict(attrs)
        require(len(values) == len(attrs), f"duplicate attribute on {name}")
        if "id" in values:
            key = values["id"] or ""
            require(key and key not in self.ids, f"invalid id {key}")
            self.ids.add(key)
        if name == "a":
            href = values.get("href") or ""
            check_href(href)
            if "nav" in self.stack:
                require(href.startswith("#"), "external navigation")
                self.links.append(href[1:])
            if href.startswith("#"):
                self.targets.append(href[1:])
        if name == "meta" and values.get("http-equiv") == "Content-Security-Policy":
            require(values.get("content") == CSP, "altered CSP")
            self.has_policy = True
        require(name not in ("link", "img", "iframe", "object", "embed", "base"),
                f"unexpected asset tag {name}")
        require("src" not in values and "srcset" not in values, "external source")
        if name == "math":
            require(values.get("xmlns") == "http://www.w3.org/1998/Math/MathML",
                    "missing MathML namespace")
            self.math_count += 1
        if re.fullmatch("h[1-6]", name):
            self.headings.append([name, values.get("id") or "", ""])
        if name not in ("meta", "input"):
            self.stack.append(name)

    def handle_endtag(self, name: str) -> None:
        require(self.stack and self.stack[-1] == name, f"unbalanced close {name}")
        self.stack.pop()

    def handle_data(self, data: str) -> None:
        if any(re.fullmatch("h[1-6]", item) for item in self.stack):
            self.headings[-1][2] += data
        if "code" not in self.stack and "pre" not in self.stack:
            require(not re.search(r"\\(?:[A-Za-z]+|[][()])", data), f"raw TeX {data[:90]}")
            self.fragments.append(data)

    def handle_startendtag(self, name: str, attrs: Attributes) -> None:
        raise ValueError(f"unexpected self-closing tag {name}")


def validate(md: str, page: str, outline: Outline) -> None:
    clean(page, "HTML")
    require(not re.search(r"@import|url\s*\(|<script\b[^>]*\bsrc\s*=|"
                          r"<(?:link|img)\b[^>]*(?:href|src)\s*=\s*['\"]?https?://",
                          page, re.I), "asset dependency")
    parser = Validator()
    parser.feed(page)
    parser.close()
    require(parser.has_policy and not parser.stack, "missing CSP or unclosed elements")
    require([tuple(row) for row in parser.headings] == outline, "heading mismatch")
    require(parser.links == [row[1] for row in outline], "navigation mismatch")
    require(all(key in parser.ids for key in parser.targets), "broken fragment")
    require(parser.math_count == md.count(r"\[") + md.count(r"\("), "math count mismatch")
    clean("".join(parser.fragments), "rendered text")


def build(md: str, repo_root: Path | None = REPO_ROOT) -> str:
    clean(md, "Markdown")
    outline = headings(md)
    require(outline, "missing heading")
    page = document(md, outline, repo_root)
    validate(md, page, outline)
    return page


def main() -> None:
    paper = REPO_ROOT / "docs" / "vision-and-concept-paper.md"
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--input-md", type=Path, default=paper)
    cli.add_argument("--out-dir", type=Path)
    cli.add_argument("--out-html", type=Path)
    args = cli.parse_args()
    outputs: list[Path] = []
    marker: Path | None = None
    if args.out_dir is not None:
        marker = args.out_dir / ".nojekyll"
        outputs.extend([args.out_dir / "index.html", marker])
    if args.out_html is not None:
        outputs.append(args.out_html)
    if not outputs:
        cli.error("specify --out-dir or --out-html")
    paths = [args.input_md, *outputs]
    for index, path in enumerate(paths):
        require(not path.is_dir(), f"expected file: {path}")
        for other in paths[:index]:
            require(path.resolve() != other.resolve(), "paths must be distinct")
            if path.exists() and other.exists():
                require(not path.samefile(other), "aliased paths")
            require(path.resolve() not in other.resolve().parents and
                    other.resolve() not in path.resolve().parents, "file used as directory")
    repo_root = REPO_ROOT if args.input_md.resolve() == paper.resolve() else None
    page = build(args.input_md.read_text(encoding="utf-8"), repo_root).encode("utf-8")
    for path in outputs:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(b"" if path == marker else page)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, IndexError, StopIteration) as error:
        sys.exit(f"build failed: {error}")
