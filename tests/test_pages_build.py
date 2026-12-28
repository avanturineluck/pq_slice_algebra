"""Standalone HTML compilation and publication checks."""
# SPDX-License-Identifier: MIT-0

from __future__ import annotations

import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT = REPO_ROOT / "scripts" / "build_pages.py"
spec = importlib.util.spec_from_file_location("build_pages", SCRIPT)
if spec is None or spec.loader is None:
    raise ImportError(str(SCRIPT))
pages = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pages)

FIXTURE = r"""# Example

[Details](#details) and [source](https://example.org/a?x=1&y=2) and [guide](lean/README.md).

## Details

See `[literal](http://example.org)` and \(a\le b\ge c\to\dots\ldots\).

\[
\frac{1}{2}
\]
"""


class PagesBuildTest(unittest.TestCase):
    def setUp(self) -> None:
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.source = self.root / "example.md"
        self.source.write_text(FIXTURE, encoding="utf-8")

    def cli(self, *args: str | Path, success: bool = True) -> None:
        result = subprocess.run(
            [sys.executable, "-W", "error", SCRIPT, *args],
            cwd=self.root, capture_output=True, text=True,
        )
        if success:
            self.assertEqual(result.returncode, 0, result.stderr)
        else:
            self.assertNotEqual(result.returncode, 0)

    def build_twice(self, *args: str | Path) -> str:
        results = []
        for name in ("first", "second"):
            folder = self.root / name
            self.cli(*args, "--out-dir", folder)
            results.append((folder / "index.html").read_bytes())
            self.assertEqual((folder / ".nojekyll").read_bytes(), b"")
        self.assertEqual(results[0], results[1])
        return results[0].decode("utf-8")

    def test_standalone_and_directory(self) -> None:
        page = self.build_twice("--input-md", self.source)
        self.assertNotIn("pq_slice_algebra", page)
        self.assertNotIn("<a ", page.partition("</header>")[0])
        self.assertNotIn("<span>", page.partition("</header>")[0])
        self.assertNotIn("<details>", page)
        self.assertNotIn("Reference Orientation (Acts 0–XIII Map)", page)
        self.assertNotIn("Repository Companion Map", page)
        output = self.root / "standalone.html"
        self.cli("--input-md", self.source, "--out-html", output)
        self.assertEqual(output.read_bytes(), page.encode("utf-8"))
        self.assertEqual(page.count("<math "), 2)
        for symbol in "≤≥→…":
            self.assertIn(f"<mo>{symbol}</mo>", page)
        self.assertIn("<mfrac>", page)
        self.assertIn('<a href="#details">Details</a>', page)
        self.assertIn('href="https://example.org/a?x=1&amp;y=2"', page)
        self.assertIn('href="lean/README.md"', page)
        self.assertIn("<code>[literal](http://example.org)</code>", page)
        self.assertIn(pages.CSP, page)

    def test_fenced_comment(self) -> None:
        md = "# Café\n\n```python\n# comment\n```\n\n## Details"
        self.assertEqual(pages.headings(md), [("h1", "café", "Café"), ("h2", "details", "Details")])
        page = pages.build(md, repo_root=None)
        self.assertIn("<pre><code># comment</code></pre>", page)
        self.assertIn('href="#café"', page)

    def test_math_text_spacing(self) -> None:
        for source, expected in ((r"\text{ for all }", "\u00a0for\u00a0all\u00a0"),
                                 (r"\text{ bytes}", "\u00a0bytes"),
                                 (r"\text{for }", "for\u00a0")):
            with self.subTest(source=source):
                self.assertIn(f"<mtext>{expected}</mtext>", pages.mathml(source))

    def test_source_spans_and_optional_laws(self) -> None:
        lines = ["# Act 0 — Start", "# Act 0 — More", "verify_law()",
                 "def _run_optional_shrincs_bridge():", "    verify_law()",
                 "def run():", "    verify_law()"]
        lines.extend(f"# Act {act} — Title" for act, _, _ in pages.ACTS[1:])
        (self.root / "pq_slice_algebra.py").write_text("\n".join(lines), encoding="utf-8")
        metrics = pages.repo_metrics(self.root)
        self.assertEqual(metrics.verified_laws, 2)
        self.assertEqual(metrics.acts[0][1], "1–7")
        self.assertEqual(metrics.acts[-1][1], "20–20")

    def test_repo_metrics(self) -> None:
        metrics = pages.repo_metrics(REPO_ROOT)
        self.assertEqual([act for act, _, _ in metrics.acts],
                         "0 I II III IV V VI VII VIII IX X XI XII XIII".split())
        self.assertGreater(metrics.verified_laws, 0)
        self.assertGreaterEqual(metrics.lean_theorems, 36)
        self.assertTrue(metrics.acts[-1][1].endswith(f"–{metrics.total_lines}"))

    def test_validation(self) -> None:
        page = pages.build(FIXTURE)
        for old, new in ((pages.CSP, ""), ('href="#example"', 'href="#details"'),
                         ("</article>", "<img src='x'></article>"), ("</article>", "</main>")):
            with self.subTest(old=old, new=new), self.assertRaises(ValueError):
                pages.validate(FIXTURE, page.replace(old, new), pages.headings(FIXTURE))

    def test_invalid_markdown(self) -> None:
        for body in (r"\alpha", "[bad](#missing)", "[bad](http://example.org)",
                     "[bad](javascript:alert)", "[bad](data:text/plain,x)",
                     "[bad](../secret)", "[bad](..#frag)", "[bad](//example.org)",
                     "/" + "home/" + "example"):
            with self.subTest(body=body), self.assertRaises(ValueError):
                pages.build("# Example\n\n" + body)

    def test_output_arguments(self) -> None:
        self.cli("--input-md", self.source, success=False)
        self.cli("--input-md", self.source, "--out-html", self.source, success=False)
        self.cli("--input-md", self.source, "--out-dir", self.root,
                 "--out-html", self.root / "index.html", success=False)
        self.assertEqual(self.source.read_text(encoding="utf-8"), FIXTURE)

    def test_living_paper_builds_cleanly(self) -> None:
        self.assertTrue((REPO_ROOT / "docs" / "vision-and-concept-paper.md").is_file())
        page = self.build_twice()
        self.assertIn(pages.CSP, page)
        self.assertIn("<math", page)
        header = page.partition("</header>")[0]
        self.assertIn('<a href="https://github.com/avanturineluck/pq_slice_algebra">pq_slice_algebra</a>', header)
        self.assertRegex(header, r"<span>[\d,]+ lines · \d+ verified laws · \d+ Lean 4 theorems</span>")
        self.assertIn("<details><summary>Reference Orientation (Acts 0–XIII Map)</summary>", page)
        self.assertIn("<details><summary>Repository Companion Map</summary>", page)
        self.assertIn("Place in a shared community endeavour", page)
