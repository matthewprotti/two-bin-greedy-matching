#!/usr/bin/env python3
"""Check the ordered and random-order (1,2) tail gaps with exact masses."""

from collections import defaultdict
from fractions import Fraction
from math import comb


HALF = Fraction(1, 2)
ONE = Fraction(1)
SMALL, LARGE = 0, 1
MAX_LENGTH = 10


def advance(states, job, p):
    """State is (small-bin load, large-bin load, fixed RK priority or None)."""
    new_states = defaultdict(Fraction)
    for (small, large, priority), mass in states.items():
        if job == "S":
            choices = [(SMALL, p), (LARGE, 1 - p)]
        elif small < 1 and large < 2:
            choices = ([(SMALL, HALF), (LARGE, HALF)] if priority is None
                       else [(priority, ONE)])
        elif small < 1:
            choices = [(SMALL, ONE)]
        elif large < 2:
            choices = [(LARGE, ONE)]
        else:
            choices = [(None, ONE)]

        for target, probability in choices:
            if probability:
                # Naming a full bin leaves its load unchanged.
                next_small = min(1, small + (target == SMALL))
                next_large = min(2, large + (target == LARGE))
                new_states[next_small, next_large, priority] += mass * probability
    return new_states


def tails(states):
    counts = [Fraction(0)] * 4
    for (small, large, _), mass in states.items():
        counts[small + large] += mass
    if sum(counts) != ONE:
        raise AssertionError("Probability mass was lost")
    return tuple(sum(counts[k:]) for k in range(5))


def check_bias(p):
    multiset_sums = defaultdict(Fraction)
    multiset_sizes = defaultdict(int)
    rv_initial = {(0, 0, None): ONE}
    rk_initial = {(0, 0, SMALL): HALF, (0, 0, LARGE): HALF}
    pending = [("", rv_initial, rk_initial)]
    nonzero_words = 0

    while pending:
        word, rv, rk = pending.pop()
        delta = tuple(x - y for x, y in zip(tails(rv), tails(rk)))
        f, m = word.count("F"), word.count("S")
        expected = Fraction(0)
        if f == 2 and m >= 1 and word.startswith("FF"):
            expected = ((1 - p) ** m - p ** m) / 4
        if delta != (0, 0, 0, expected, 0):
            raise AssertionError((p, word, delta, expected))
        nonzero_words += delta[3] != 0
        multiset_sums[f, m] += delta[3]
        multiset_sizes[f, m] += 1
        if len(word) < MAX_LENGTH:
            for job in ("F", "S"):
                pending.append((word + job, advance(rv, job, p), advance(rk, job, p)))

    for (f, m), size in multiset_sizes.items():
        if size != comb(f + m, f):
            raise AssertionError(("word count", f, m, size))
        observed = multiset_sums[f, m] / size
        expected = Fraction(0)
        if f == 2 and m >= 1:
            expected = ((1 - p) ** m - p ** m) / (4 * comb(m + 2, 2))
        if observed != expected:
            raise AssertionError((p, f, m, observed, expected))

    return sum(multiset_sizes.values()), len(multiset_sizes), nonzero_words


def main():
    counts = [check_bias(Fraction(i, 8)) for i in range(9)]
    words, multisets, nonzero = map(sum, zip(*counts))
    print(f"PASS: {len(counts)} biases, {words:,} bias-word evaluations, "
          f"{5 * words:,} tail checks, {multisets:,} random-order multiset checks, "
          f"{nonzero} nonzero ordered gaps.")


if __name__ == "__main__":
    main()
