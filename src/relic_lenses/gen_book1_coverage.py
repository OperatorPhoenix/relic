"""Generate Book 1 claim-by-claim coverage summary directly from disk (zero hand-typed counts).

Pure Python stdlib, `-I -P -B -O`-safe (`0` bare `assert`s).
Scans a Book 1 reference specification for native claim IDs `B1Ck-Cxx` (`B1.C1` through `B1.C10`)
and verifies exact individual coverage across `books/*.md`.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import re
from typing import Any


def compute_book1_coverage(book1_source: Path, books_dir: Path) -> dict[str, Any]:
    """Scan `book1_source` for `B1Ck-Cxx` IDs and verify exact occurrences in `books_dir/*.md`."""
    b1_text = book1_source.read_text(encoding="utf-8")
    corpus_files = sorted(books_dir.glob("*.md"))
    corpus = "\n".join(p.read_text(encoding="utf-8") for p in corpus_files if p.is_file())

    sections = re.split(r"(?m)^## (B1\.C\d+)\s+[\u2014\-]+\s+(.+)$", b1_text)
    rows: list[dict[str, Any]] = []
    tot_all = 0
    tot_cov = 0
    for i in range(1, len(sections), 3):
        chap = sections[i]
        title = sections[i + 1].strip()
        body = sections[i + 2]
        num = chap.replace(".", "")
        claims = sorted(set(re.findall(rf"\b{num}-C\d+\b", body)))
        covered = [c for c in claims if re.search(rf"\b{re.escape(c)}\b", corpus)]
        uncovered = [c for c in claims if c not in covered]
        tot_all += len(claims)
        tot_cov += len(covered)
        pct = 100.0 * len(covered) / max(len(claims), 1)
        status = "COMPLETE" if not uncovered else ("PARTIAL" if covered else "UNTOUCHED")
        rows.append({
            "chapter": chap,
            "title": title,
            "total_claims": len(claims),
            "covered": len(covered),
            "uncovered": len(uncovered),
            "coverage_pct": round(pct, 2),
            "status": status,
            "uncovered_ids": uncovered,
        })
    return {
        "total_claims": tot_all,
        "total_covered": tot_cov,
        "total_uncovered": tot_all - tot_cov,
        "coverage_pct": round(100.0 * tot_cov / max(tot_all, 1), 2),
        "chapters": rows,
    }


def render_book1_coverage_markdown(summary: dict[str, Any]) -> str:
    lines = [
        "# RELIC Book 1 Claim-by-Claim Coverage Ledger",
        "",
        "| Chapter | Title | Claims | Covered | Uncovered | Coverage | Status |",
        "|---|---|---:|---:|---:|---:|---|",
    ]
    for row in summary["chapters"]:
        lines.append(
            f"| `{row['chapter']}` | {row['title']} | {row['total_claims']} | "
            f"{row['covered']} | {row['uncovered']} | {row['coverage_pct']:.1f}% | **{row['status']}** |"
        )
    lines.append(
        f"| **TOTAL** | **RELIC Book 1 (`B1.C1-B1.C10`)** | **{summary['total_claims']}** | "
        f"**{summary['total_covered']}** | **{summary['total_uncovered']}** | "
        f"**{summary['coverage_pct']:.1f}%** | **{summary['total_covered']}/{summary['total_claims']}** |"
    )
    lines.append("")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Compute Book 1 claim coverage against books/*.md.")
    ap.add_argument("--book1-source", type=Path, required=True)
    ap.add_argument("--books-dir", type=Path, required=True)
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args(argv)
    summary = compute_book1_coverage(args.book1_source, args.books_dir)
    md = render_book1_coverage_markdown(summary)
    if args.out is not None:
        args.out.write_bytes(md.encode("utf-8"))
    else:
        print(md)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
