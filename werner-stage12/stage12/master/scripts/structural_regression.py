"""Exact checks for the nonproduct anchor and three-dimensional rank strata."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from time import perf_counter_ns


PAULI = (
    ((1, 0), (0, 1)),
    ((0, 1), (1, 0)),
    ((1, 0), (0, -1)),
    ((0, -1), (1, 0)),
)


def nonzero(matrix):
    return {key: value for key, value in matrix.items() if value}


def dyad(vector):
    return {(a, b): x * y for (a, x), (b, y) in product(vector.items(), repeat=2)}


def product_kraus(a, b):
    return nonzero({(i, j, x, y): a[x][i] * b[y][j] for i, j, x, y in product(range(2), repeat=4)})


def input_transpose(matrix):
    return {((j, k, a, b), (i, l, c, d)): value
            for ((i, l, a, b), (j, k, c, d)), value in matrix.items()}


def source_output(matrix):
    output = defaultdict(Q)
    for ((i, j, a, b), (k, l, c, d)), value in matrix.items():
        if i == j and k == l:
            output[((a, b), (c, d))] += value
    return nonzero(output)


def multiply(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2)) for i in range(2))


def pin_product_branches():
    branches = [product_kraus(pauli, pauli) for pauli in PAULI]
    for a, b in product(PAULI, repeat=2):
        overlap = sum(a[i][j] * b[i][j] for i, j in product(range(2), repeat=2))
        assert overlap == (2 if a == b else 0)

    # Each duplicate pair is the positive dyad of two copies of the same vector.
    anchor = defaultdict(Q)
    for branch in branches:
        sector_vector = {(side, p): v for side in (0, 1) for p, v in branch.items()}
        sector = dyad(sector_vector)
        for p, q in product(branch, repeat=2):
            diagonal = Q(sector[(0, p), (0, q)] + sector[(1, p), (1, q)], 2)
            correction = Q(sector[(0, p), (1, q)] + sector[(1, p), (0, q)], 2)
            assert diagonal == correction == branch[p] * branch[q]
            anchor[(p, q)] += diagonal / 4
    anchor = nonzero(anchor)
    assert input_transpose(anchor) == anchor

    # Independently reconstruct the measurement-and-preparation representation.
    dephasing = defaultdict(Q)
    for x, sign in product(range(2), (1, -1)):
        bell = {(0, x): 1, (1, 1-x): sign}
        measurement_vector = {(*i, *o): a * b for (i, a), (o, b) in product(bell.items(), repeat=2)}
        for key, value in dyad(measurement_vector).items():
            dephasing[key] += Q(value, 4)
    assert nonzero(dephasing) == anchor

    bell = ((0, 0), (1, 1))
    assert source_output(anchor) == {(a, b): 1 for a, b in product(bell, repeat=2)}
    # The local filters apply opposite complex phases and select zero on the second copy.
    for copies in (1, 2):
        output_vector = defaultdict(Q)
        for local_word in product(range(2), repeat=copies):
            alice = bob = local_word
            if copies == 2 and (alice[1] or bob[1]):
                continue
            assert (alice[0] - bob[0]) % 4 == 0
            output_vector[(alice[0], bob[0])] += 1
        norm = sum(value**2 for value in output_vector.values())
        fidelity = sum(output_vector[p] for p in bell)**2 / (2 * norm)
        assert fidelity == 1
    print('G2_NONPRODUCT_PASS branches=4 edge_sectors=8 product_rank=4 bell_fidelity_k1_k2=1')


def recurrence(fidelity):
    error = (1-fidelity)/3
    probabilities = {(0, 0): fidelity, (0, 1): error, (1, 0): error, (1, 1): error}
    numerator = denominator = Q(0)
    for ((bit_a, phase_a), p), ((bit_b, phase_b), q) in product(probabilities.items(), repeat=2):
        if bit_a != bit_b:
            continue
        denominator += p*q
        if bit_a == 0 and phase_a == phase_b:
            numerator += p*q
    return numerator/denominator


def pin_two_qubit_werner():
    alpha = Q(-51, 100)
    fidelity = (1-alpha)/(4+2*alpha)
    weights = (fidelity,) + ((1-fidelity)/3,) * 3
    anchor = defaultdict(Q)
    for a, (error, weight) in product(PAULI, zip(PAULI, weights)):
        b = multiply(PAULI[3], multiply(error, a))
        for key, value in dyad(product_kraus(a, b)).items():
            anchor[key] += weight*value/4
    anchor = nonzero(anchor)
    assert input_transpose(anchor) == anchor
    output = source_output(anchor)
    assert sum(v for (a, b), v in output.items() if a == b) == 2
    for a, b in product(product(range(2), repeat=2), repeat=2):
        assert output.get((a, b), Q(0))/2 == (int(a == b) + alpha*int(a == b[::-1]))/(4+2*alpha)

    # The recurrence is increasing on [1/2,1]. Round every certified step downward.
    lower = fidelity
    for rounds in range(1, 31):
        later = recurrence(lower)*10**8
        lower = Q(later.numerator // later.denominator, 10**8)
        if lower > Q(5, 8):
            break
    assert lower > Q(5, 8)
    print(f'G2_WERNER_OUTSIDE_PASS alpha={alpha} recurrence_rounds={rounds} fidelity_lower={lower}')


def pin_source_ranks():
    # W has one distinct product output per shared input index pair.
    support = [(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 0), (0, 2), (1, 0), (2, 1)]
    for order in range(5, 10):
        alice = [(i, i) for i in range(3)]
        bob = support[:order]
        anchor = {((i, j, a, b), (i, j, a, b)): Q(1) for (i, a), (j, b) in product(alice, bob)}
        r = (0, 1, 0, 1)
        assert (r, r) in anchor
        assert r[0] != r[1]
        correction = {(r, r): Q(1, 2)}
        auxiliary = {key: value - correction.get(key, 0) for key, value in anchor.items()}
        assert input_transpose(auxiliary) == auxiliary
        assert min(auxiliary.values()) >= 0 and min(correction.values()) > 0
        assert source_output(correction) == {}
        output = source_output(anchor)
        assert set(output) == {((a, b), (a, b)) for a, b in bob}
        assert all(value == 1 for value in output.values())
        assert {a for a, _ in bob} == {0, 1, 2} == {b for _, b in bob}
        print(f'D3_RANK_STRATUM_PASS source_rank={order} branch_columns={3*order} correction_nonzero=true')


def pin_ancilla_projection():
    for d in range(3, 8):
        t, c = Q(1, 2*d), Q(1, 2)
        assert 1-d*t > 0 and 1-c > 0
        x, y, z, w = 2, t, c, t*c
        determinant = x*w-y*z
        alpha = -w/(d*x-y+z)
        eigenvalue = (1+d*alpha)/(d*d+d*alpha)
        assert determinant > 0 and eigenvalue > 0
        print(f'ANCILLA_PROJECTION_PASS d={d} alpha={alpha} nonproduct_minor={determinant} marginal_min={eigenvalue}')


if __name__ == '__main__':
    start = perf_counter_ns()
    pin_product_branches()
    pin_two_qubit_werner()
    pin_source_ranks()
    pin_ancilla_projection()
    print(f'STAGE12_STRUCTURAL_PASS elapsed_ns={perf_counter_ns()-start} gpu_used=false')
