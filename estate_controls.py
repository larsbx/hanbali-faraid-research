"""Synthetic FAR-01 comparisons. Generate only from fixed constants, never supplied text."""
from fractions import Fraction
from itertools import product
from pathlib import Path


def render():
    lines = ["import HanbaliFaraid", "open Hanbali Hanbali.Faraid"]
    accepted = 0
    for gross, weights, denom in product((-1, 5, 6, 7, 13), ((), (0,), (0, 3), (1, 2), (2, 1), (3,)), (0, 2, 3, 4)):
        net = gross - 1 - 2 - 3
        valid = net > 0 and denom > 0 and all(w > 0 for w in weights)
        if valid:
            shares = [Fraction(net * w, denom) for w in weights]
            valid = sum(shares) == net
        claims = ", ".join(f"⟨{i}, 7, .satisfied, {w}⟩" for i, w in enumerate(weights))
        estate = f"⟨({gross}), 1, 2, 3, .satisfied, .satisfied⟩"
        result = "none"
        if valid:
            accepted += 1
            rows = ", ".join(f"({i}, {share * denom})" for i, share in enumerate(shares))
            result = f"some ([{rows}], {denom})"
        lines.append(f"#guard decide (preview ⟨{estate}, [{claims}], {denom}⟩ = {result})")
    if accepted != 6 or len(lines) != 122:
        raise ValueError("Oracle coverage drift")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    Path("EstateControls.lean").write_text(render())
    print("Generated 120 synthetic comparisons: 6 positive, 114 refusals")
