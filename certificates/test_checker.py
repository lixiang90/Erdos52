"""Finite regression tests for prefix costs and the proof checker."""

import gzip
from itertools import product
import json
from pathlib import Path


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def weights():
    # Compare the two representations of the mixed costs in Section 8.5.
    cases = 0
    for m, ell in product(range(2, 13), range(3)):
        r = ell + 1
        k = m + r
        initial = -1 + m
        raw = initial + 2 * r + sum(min(j, r) for j in range(1, k - 1))
        coeff = [2 + sum(j >= a for j in range(1, k - 1)) for a in range(r + 1, k + 1)]
        require(coeff == list(range(m, 1, -1)) + [2], "noisy weights")
        require(raw - 2 * m == m * ell + r * (r + 1) // 2 - 1, "raw weights")
        # The 0..ell sequence of hinge differences must telescope, also for K<0.
        for e, K in product(range(8), range(-2, 13)):
            fee = sum(min(e, max(0, j * e - K)) for j in range(1, ell + 1))
            require(fee == max(0, ell * e - K) - max(0, -K), "hinge")
            cases += 1
    return cases


def tamper():
    from check_mixed_layers import setup

    path = Path(__file__).with_name("check_mixed_layers.json.gz")
    with gzip.open(path, "rt", encoding="utf8") as stream:
        data = json.load(stream)
    part = data["q_high"]
    require(setup("q_high").verify(part) == (1, 7, 32), "control")
    bad = part[:-1]
    short = part[1]
    require(short[0] == "false", "control leaf")
    corruptions = (
        bad,
        [True] + part[1:],
        [len(data) + 50000] + part[1:],
        part + part[1:2],
        [part[0], *reversed(part[1:])],
        ["false"],
        ["false", [short[1][0], 0]],
        ["false", [short[1][0], True]],
        ["false", [True, 1]],
        ["false", [short[1][0], -1]],
        ["false", [short[1][0], 0.5]],
        ["false", [9999999, 1]],
    )
    for fake in corruptions:
        try:
            setup("q_high").verify(fake)
        except ValueError:
            continue
        raise ArithmeticError("accepted bad certificate")
    return len(corruptions)


if __name__ == "__main__":
    print("prefix and hinge tests", weights())
    print("corrupted proofs rejected", tamper())
