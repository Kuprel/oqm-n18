"""Exact one-bit Bell score checker for binary projective measurements.

Run with Python 3.9+ and no other packages. Scores are unnormalized sums over
input pairs. Input scalars should be integers or fractions.Fraction instances.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product

OUTCOMES = (-1, 1)


def classical(payoff, nx, ny, bits=1):
    """The true deterministic optimum, hence the optimum with shared randomness.

    payoff(x, y, a, b) returns the payment for the two setting indices and
    the two signs. Both signaling and nonsignaling strategies are allowed.
    """
    if bits not in (0, 1):
        raise ValueError("use zero or one bit")
    replies = list(product(OUTCOMES, repeat=ny))
    scores = {
        r: [max(sum(payoff(x, y, a, r[y]) for y in range(ny)) for a in OUTCOMES)
            for x in range(nx)]
        for r in replies
    }
    if bits == 0:
        return max(sum(row) for row in scores.values())
    return max(sum(max(u, v) for u, v in zip(scores[r], scores[s]))
               for r, s in combinations_with_replacement(replies, 2))


def quantum(payoff, alice, bob, c, s):
    """Score at cos(2 theta)=c, sin(2 theta)=s, p=(1+c)/2."""
    if not (c*c + s*s == 1 and c >= 0 and s >= 0):
        raise ValueError("a first-quadrant unit pair (c,s) is required")
    for v in (*alice, *bob):
        if len(v) != 3 or sum(x*x for x in v) != 1:
            raise ValueError("a unit Bloch vector is required")
    ans = F(0)
    for x, (ax, ay, az) in enumerate(alice):
        for y, (bx, by, bz) in enumerate(bob):
            corr = az*bz + s*(ax*bx - ay*by)
            total = F(0)
            for a, b in product(OUTCOMES, repeat=2):
                prob = F(1, 4)*(1 + a*c*az + b*c*bz + a*b*corr)
                if prob < 0:
                    raise ValueError("negative Born probability")
                ans += payoff(x, y, a, b)*prob
                total += prob
            if total != 1:
                raise ValueError("probabilities do not sum to one")
    return ans


def brute(payoff, nx, ny):
    """Independent check for small cases. Enumerate Alice's output and message
    on every input, then optimize each Bob table entry independently."""
    return max(
        sum(max(sum(payoff(x, y, a, b)
                    for x, (a, msg) in enumerate(policy) if msg == m)
                for b in OUTCOMES)
            for m in (0, 1) for y in range(ny))
        for policy in product(tuple(product(OUTCOMES, (0, 1))), repeat=nx)
    )


def chsh(x, y, a, b):
    return (-1 if x == y == 1 else 1)*a*b


def run_tests():
    # |psi> = (2|00> + |11>)/sqrt(5). Alice measures Z or X.
    c, s = F(3, 5), F(4, 5)
    alice = [(0, 0, 1), (1, 0, 0)]
    bob = [(c, 0, s), (-c, 0, s)]
    local = classical(chsh, 2, 2, bits=0)
    q = quantum(chsh, alice, bob, c, s)
    one = classical(chsh, 2, 2)
    assert (local, q, one) == (2, F(64, 25), 4)
    print(f"CHSH at p=4/5   local {local}   quantum {q}   one bit {one}")
    # A general correlation-only score can never give a counterexample.
    # Exercise the checker with asymmetric input-dependent marginals.
    from random import Random
    rng = Random(2389)
    for _ in range(24):
        entries = {k: rng.randint(-7, 7)
                   for k in product(range(3), range(4), OUTCOMES, OUTCOMES)}
        def pay(x, y, a, b):
            return entries[x, y, a, b]
        assert classical(pay, 3, 4) == brute(pay, 3, 4)
    print("24 independent enumerations agree on asymmetric 3-by-4 tests.")


if __name__ == "__main__":
    run_tests()
