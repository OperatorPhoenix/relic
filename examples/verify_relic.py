#!/usr/bin/env python3
"""Runnable end-to-end verification example for `relic-lenses` (`-I -P -B -O`-safe)."""
from __future__ import annotations

from fractions import Fraction
import json

import relic_lenses as relic
from relic_lenses.cli import run_self_check


def main() -> int:
    rep = run_self_check()
    if not rep["all_pass"]:
        raise RuntimeError(f"relic-lenses self-check failed: {rep}")
    # Quick exact quiescent cost-aliasing unmasking demonstration
    c = relic.certify_quiescent_aliasing_with_vk(
        Fraction(1, 5), Fraction(1, 5), Fraction(13, 5), Fraction(13, 5),
        Fraction(1, 1), Fraction(1, 2), Fraction(1, 2), Fraction(1, 4), steps=8,
    )
    relic.relic_check(c["holds"] and relic.verify_relic_receipt_integrity(c)["verified"], "EX-ALIAS", "Aliasing failed")
    print(json.dumps({
        "example_ok": True,
        "checks": rep["checks"],
        "quiescent_final_separation": c["summary"]["final_separation"],
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
