"""Check selected two- and three-copy filters with exact real rationals."""

from fractions import Fraction
from itertools import product
from math import prod

QUBITS = tuple(product(range(2), repeat=2))


def entry(a, b, c, d, *, partial_transpose=False):
    if partial_transpose:
        b, d = d, b
    numerator = prod(
        23 * (i == r and j == s) - 3 * (i == s and j == r)
        for i, j, r, s in zip(a, b, c, d, strict=True)
    )
    return Fraction(numerator, 1448**len(a))


def sandwich(left, right, *, partial_transpose=False):
    return sum(
        x * y * entry(a, b, c, d, partial_transpose=partial_transpose)
        for (a, b), x in left.items() for (c, d), y in right.items()
    )


def branch(alice, bob):
    rows = {
        (i, j): {(a, b): x * y for a, x in alice[i].items() for b, y in bob[j].items()}
        for i, j in QUBITS
    }
    output = {(i, j): sandwich(rows[i], rows[j]) for i, j in product(QUBITS, repeat=2)}
    singlet = rows[0, 1].copy()
    for key, value in rows[1, 0].items():
        singlet[key] = singlet.get(key, 0) - value
    pt_expectation = sandwich(singlet, singlet, partial_transpose=True)
    return output, pt_expectation


def check(copies, label, filters):
    branches = [branch(alice, bob) for alice, bob in filters]
    output = {p: sum(matrix[p] for matrix, _ in branches) for p in branches[0][0]}
    assert all(output[i, j] == output[j, i] for i, j in output)
    trace = sum(output[i, i] for i in QUBITS)
    bell = Fraction(sum(output[(i, i), (j, j)] for i, j in QUBITS), 2)
    pt_expectation = sum(value for _, value in branches)
    assert pt_expectation == trace - 2 * bell and pt_expectation >= 0
    if label == "zero":
        assert all(value == 0 for value in output.values())
        print(f"d=8 copies={copies} {label}: trace=0")
        return
    assert trace > 0
    delta = 4 * bell - trace
    assert delta <= 0 or delta**2 <= 2 * trace**2
    print(f"d=8 copies={copies} {label}: trace={trace} fidelity={bell / trace} "
          f"unnormalized_singlet_expectation={pt_expectation}")


def main():
    if not __debug__:
        raise SystemExit("Run without Python's optimization flag to enable assertions.")
    cases = 0
    for copies in (2, 3):
        a, b, c, d = ((i,) * copies for i in range(4))
        computational = ({a: 1}, {b: 1})
        collective_a = ({a: 1, b: Fraction(1, 3)}, {c: -1, d: Fraction(2, 3)})
        collective_b = ({a: Fraction(1, 2), c: 1}, {b: -1, d: Fraction(3, 5)})
        for label, filters in (
            ("basis", [(computational, computational)]),
            ("collective", [(collective_a, collective_b)]),
            ("two-branches", [(collective_a, collective_b), (computational, computational)]),
            ("zero", [(({}, {}), collective_b)]),
        ):
            check(copies, label, filters)
            cases += 1
    print(f"D8_EXACT_PASS cases={cases}")


if __name__ == "__main__":
    main()
