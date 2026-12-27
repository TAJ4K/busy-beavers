"""Find and check the two-state, five-symbol blanker in Five.lean.

Run with Python 3.10+ and no arguments for a fast independent replay. Pass
--search to screen 400 transition tables containing the same eight fixed
instructions. This smaller search reproduces the discovery. Its cutoffs only
limit candidate selection. The Lean proof does not rely on this program.

A configuration consists of a short word, a head index, and a right tail
of n positive copies of symbol 2. The head can stand on the first tail
cell. A and B then have simple sweeps. The A sweep leaves a block of
n + 1 ones which we process in pairs.
"""

import sys
from argparse import ArgumentParser
from itertools import product
from typing import NamedTuple

WITNESS = "1RB4RA1RA4RB0LA_2LB3LA0RB4RA2RB"


class Pair(NamedTuple):
    # C(L11, n) -> C(L, n + delta), at cost slope*n + constant.
    # C(S, n) reads the final cell of S in B, with n twos on its right.
    delta: int
    slope: int
    constant: int


class Result(NamedTuple):
    steps: int
    expansions: int
    pairs: Pair


def instructions(machine):
    code = machine.replace("_", "")
    assert len(code) == 30
    assert code[:9] == "1RB4RA1RA" and code[12:24] == "0LA2LB3LA0RB"
    return [
        (int(code[j]), 1 if code[j + 1] == "R" else -1, int(code[j + 2] == "B"))
        for j in range(0, 30, 3)
    ]


def pair_rule(table):
    """Symbolically run a pair with a protected nonblank prefix.

    The input tail length is n and the current length is n + delta.
    A B sweep erases the tail in n + delta steps. It turns on the
    next zero and prints n + delta + 1 twos heading back. An A exit
    or a premature move to the protected prefix rejects the rule.
    """
    word = [1, 1]
    head, state = 1, 1
    delta = slope = constant = 0
    for _ in range(50):
        if head < 0:
            return None
        if head == len(word):
            if state == 0:
                return None
            slope += 2
            constant += 2 * delta + 1
            delta += 1
            while word and word[-1] == 0:
                word.pop()
                delta += 1
                constant += 1
            if not word:
                return Pair(delta, slope, constant)
            head = len(word) - 1
        else:
            word[head], move, state = table[5 * state + word[head]]
            head += move
            constant += 1
    return None


def replay(machine, budget=200_000):
    table = instructions(machine)
    rule = pair_rule(table)
    if rule is None:
        return None

    # A0, B0 put the machine at C(1, 1) in two steps.
    word = [1]
    n, head, state, steps, expansions = 1, 0, 1, 2, 0
    for _ in range(budget):
        if len(word) > 80 or n.bit_length() > 16_000:
            return None
        if head == len(word):
            live = any(word)
            if state == 1:
                if not live:
                    # The last 2 disappears on the last B2 transition.
                    return Result(steps + n, expansions, rule)
                steps += 2 * n + 1
                n += 1
                head -= 1
                continue

            # A2^n, A0, B0 leave C(word ++ 1^(n+1), 1).
            # At least one fixed mark must survive every pair reduction.
            if not live:
                return None
            expansions += 1
            pairs, odd = divmod(n + 1, 2)
            steps += n + 2
            steps += (rule.slope + rule.constant) * pairs
            steps += rule.slope * rule.delta * pairs * (pairs - 1) // 2
            if odd:
                word.append(1)
            head, state, n = len(word) - 1, 1, 1 + rule.delta * pairs
            continue

        # The positive tail shields ordinary single transitions from
        # blanking. Keep twos on the right in the tail when possible.
        word[head], move, state = table[5 * state + word[head]]
        head += move
        steps += 1
        if head < 0:
            word.insert(0, 0)
            head = 0
        while head and word[0] == 0:
            word.pop(0)
            head -= 1
        while len(word) > head + 1 and word[-1] == 2:
            word.pop()
            n += 1
    return None


def search():
    ops = ["".join(op) for op in product("01234", "LR", "AB")]
    best = 0
    winner = None
    for a3, b4 in product(ops, repeat=2):
        machine = f"1RB4RA1RA{a3}0LA_2LB3LA0RB4RA{b4}"
        result = replay(machine, 200_000)
        if result and result.steps > best:
            best, winner = result.steps, machine
            print(machine, len(str(best)), "decimal digits")
    return winner


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(12_000)
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true")
    args = parser.parse_args()
    candidate = search() if args.search else WITNESS
    assert candidate == WITNESS
    score = replay(candidate)
    assert score and score.pairs == Pair(7, 10, 38)
    assert score.expansions == 6820 and 10**7422 < score.steps < 10**7423
    print(candidate)
    print(score.steps)
