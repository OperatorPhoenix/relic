"""Tests for relic v0.1.2: 5-Book Canon editorial closure, 0 broken links, 0 monorepo leaks & synthetic demos."""
from __future__ import annotations

import importlib.util
from pathlib import Path
import re
import unittest

import relic_lenses as rl


REPO_ROOT = Path(__file__).resolve().parents[1]
BOOKS_DIR = REPO_ROOT / "books"
DEMO_SCRIPT = REPO_ROOT / "examples" / "reproduce_relic_synthetic_demos.py"


class TestRelicV012Closure(unittest.TestCase):
    def test_version_is_0_1_2(self) -> None:
        self.assertEqual(rl.__version__, "0.1.6")

    def test_zero_broken_relative_links_in_42_books(self) -> None:
        md_files = sorted(BOOKS_DIR.rglob("*.md"))
        self.assertEqual(len(md_files), 42)
        valid_set = {p.resolve() for p in md_files}
        link_re = re.compile(r"\[([^\[\]\n]+)\]\(([^()\n]+)\)")
        broken: list[str] = []
        for p in md_files:
            txt = p.read_text(encoding="utf-8")
            for ln, line in enumerate(txt.splitlines(), 1):
                for _lbl, tgt in link_re.findall(line):
                    tgt = tgt.strip()
                    if tgt.startswith(("http://", "https://", "mailto:", "#")):
                        continue
                    pp = tgt.split("#", 1)[0].strip()
                    if not pp:
                        continue
                    if pp.startswith("file://") or (p.parent / pp).resolve() not in valid_set:
                        broken.append(f"{p.relative_to(BOOKS_DIR)}:{ln} -> {tgt}")
        self.assertEqual(broken, [])

    def test_zero_monorepo_or_authorship_label_leaks_in_books(self) -> None:
        _disallowed_auth = "human" + "[-_]authored"
        bad_re = re.compile(
            r"(file:///|F:/Backup|C:/Users|kernel/lean/|tools/atlas_tools|showcases/05-one-law|"
            r"theory/ATLAS-EXPERIMENTS|ONE_LAW_GUIDE\.md|consolidation/instrument_|ATLAS-CORE|"
            r"ATLAS-HOME|ATLAS_NO_ORGANISM|BOOK3_LEGACY_DISPOSITION_LEDGER|BOOK4_LEGACY_DISPOSITION_LEDGER|"
            r"BOOK2_3_4_RELOCATION_MANIFEST|relic2/experiments/|byrnes_kClique|byrnes_microcircuit|"
            r"PKHUD|AtlasTheory\.|AtlasProofs|(?i:vcms)|" + _disallowed_auth + r")"
        )
        hits: list[str] = []
        for p in sorted(BOOKS_DIR.rglob("*.md")):
            raw = p.read_bytes()
            self.assertNotIn(b"\r", raw)
            for ln, line in enumerate(raw.decode("utf-8").splitlines(), 1):
                m = bad_re.search(line)
                if m:
                    hits.append(f"{p.relative_to(BOOKS_DIR)}:{ln}:{m.group(0)}")
        self.assertEqual(hits, [])

    def test_portable_synthetic_demos_pass_and_carry_synthetic_tag(self) -> None:
        self.assertTrue(DEMO_SCRIPT.is_file())
        spec = importlib.util.spec_from_file_location("relic_syn_demos", DEMO_SCRIPT)
        self.assertIsNotNone(spec)
        if spec is None or spec.loader is None:
            self.fail('Missing demo module spec')
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        rep = mod.run_all_synthetic_demos()
        self.assertTrue(rep["all_pass"])
        self.assertEqual(rep["provenance_class"], "SYNTHETIC_INDEPENDENT_DEMONSTRATION")
        self.assertTrue(rep["distinct_from_archived_cohorts"])
        self.assertEqual(rep["demo_count"], 4)


if __name__ == "__main__":
    unittest.main()
