"""Replay the Stage 7 low-dimensional exact witnesses and symmetry checks."""

import argparse
import json
import random
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from pathlib import Path

WITNESS_DATA = Path(__file__).resolve().parent / "data"


def elementary(d, transpose, row, column, a, b):
    if transpose == 0:
        return int(row == column and a == b)
    if transpose == -1:
        return int(row == b and column == a)
    return int(row == a and column == b)


def spectator_matrix(d):
    """Pair CP-primitive test on e0 tensor the all-ones vector."""
    return tuple(
        tuple(
            sum(
                elementary(d, left, i, j, 0, 0)
                * elementary(d, right, i, j, a, b)
                for i, j, a, b in product(range(d), repeat=4)
            )
            for right in (0, 1)
        )
        for left in (0, -1)
    )


def primitive_outer_entry(d, left, right, x, y, a, b):
    """Exact real or Gaussian-rational component of a local primitive image."""
    i, j = a
    k, l = b
    if left == 0 and right == 0:
        return int(i == k and j == l) * sum(x[key] * y[key] for key in x)
    if left == 0 and right == 1:
        return int(i == k) * sum(x[z, j] * y[z, l] for z in range(d))
    if left == -1 and right == 0:
        return int(j == l) * sum(x[k, z] * y[i, z] for z in range(d))
    return x[k, j] * y[i, l]


def omega_primitive(d, v, top, bottom, left, right, flip_alice=False, flip_bob=False):
    w = {key: F(key[0] == key[1]) - v[key] for key in v}
    if flip_alice or flip_bob:
        signs = {(i, j): (-1)**(int(flip_alice and i == 0) + int(flip_bob and j == 0))
                 for i, j in v}
        v = {key: z * signs[key] for key, z in v.items()}
        w = {key: z * signs[key] for key, z in w.items()}

    def rayleigh(x, y, a, b):
        return sum(
            a[i] * primitive_outer_entry(d, left, right, x, y, i, j) * b[j]
            for i, j in product(a, b)
            if a[i] and b[j]
        )

    cross = rayleigh(v, w, top, bottom)
    assert cross == rayleigh(w, v, bottom, top)
    return rayleigh(w, w, top, top) + 2 * cross + rayleigh(v, v, bottom, bottom)


def omega_coefficients(d, vectors, flip_alice=False, flip_bob=False):
    return tuple(
        F((-1 if left == -1 else 1)
          * omega_primitive(d, *vectors, left, right, flip_alice, flip_bob))
        for right, left in product((0, 1), (0, -1))
    )


def source_vectors(file_name):
    artifact = json.loads((WITNESS_DATA / file_name).read_text(encoding="utf-8"))
    denominator = artifact["denominator"]
    keys = list(product(range(7), repeat=2))
    assert artifact["dimension"] == 7 and denominator > 0
    vectors = []
    for vector in artifact["vectors"]:
        assert all(imag == 0 for _, imag in vector)
        vectors.append(
            {key: F(real, denominator) for key, (real, _) in zip(keys, vector, strict=True)}
        )
    assert len(vectors) == 3
    return vectors


def replay_source_witness(file_name):
    return omega_coefficients(7, source_vectors(file_name))


def one_copy_witnesses():
    """Re-derive the complete source witness interval signs without importing its code."""
    interval_data = {}
    for d in range(2, 7):
        n = (d*d, -d*(d-2)*(d-3), (d-2)*(-d*d+3*d-3), (d-1)*(d*d+2*d-4))
        value = lambda x: sum(b * x**j for j, b in enumerate(n))
        derivative = lambda x: sum(j * b * x**(j-1) for j, b in enumerate(n) if j)
        interval_data[str(d)] = []
        for lo, hi in ((F(1, d), F(1, 2)), (F(1, 2), F(1))):
            span = (hi - lo) / 3
            b = (value(lo), value(lo) + span * derivative(lo),
                 value(hi) - span * derivative(hi), value(hi))
            assert min(b) > 0
            interval_data[str(d)].append((lo, hi, b))
    primary = replay_source_witness("d7_omega_ppt_witness.json")
    centered = replay_source_witness("d7_omega_variable_l_witness.json")
    interval_data["7"] = []
    for coefficients, lo, hi in (
        (primary, F(1, 7), F(61, 100)),
        (centered, F(61, 100), F(17, 25)),
        (primary, F(17, 25), F(1)),
    ):
        a, b, c, e = coefficients
        p, q, r = 7*c-a, 7*a-b+7*e-c, 7*b-e
        value = lambda x: p + q*x + r*x*x
        bernstein = (value(lo), value(lo)+(hi-lo)*(q+2*r*lo)/2, value(hi))
        slope = (c + e * lo, c + e * hi)
        assert max(bernstein + slope) < 0
        interval_data["7"].append((lo, hi, bernstein, slope))
    assert sum(c * w for c, w in zip(primary, (5, 3, 10, 6), strict=True)) == -F(129415, 1048576)
    return interval_data


def gaussian_parts(left, right):
    xr, xi = left
    yr, yi = right
    return ((xr, yr, 1, 0), (xi, yi, 1, 0), (xi, yr, 0, 1), (xr, yi, 0, -1))


def complex_primitive(d, left, right, x, y, a, b):
    real = imag = F(0)
    for v, w, r, i in gaussian_parts(x, y):
        value = primitive_outer_entry(d, left, right, v, w, a, b)
        real += r * value
        imag += i * value
    return real, imag


def a1_random_pins():
    rng = random.Random(261134921)
    results = []
    for d in range(2, 8):
        k = spectator_matrix(d)
        mixing = (F(1), F(1, d))
        assert k == tuple(
            tuple(d*d*x*y for y in mixing)
            for x in mixing
        )
        randq = lambda: F(rng.randrange(-5, 6), rng.randrange(1, 8))
        local_basis = tuple(product(range(d), repeat=2))
        component = lambda: {key: randq() for key in local_basis}
        tests = 0
        for _ in range(4):
            x, y = (component(), component()), (component(), component())
            assert any(x[1][key]*y[0][key] != x[0][key]*y[1][key] for key in local_basis)
            ell = tuple(tuple(randq() for _ in range(2)) for _ in range(2))
            em = tuple(tuple(randq() for _ in range(2)) for _ in range(2))
            leff, meff = (tuple(sum(t * w for t, w in zip(row, mixing, strict=True))
                                for row in coefficients) for coefficients in (ell, em))
            for a, b in (
                (rng.choice(local_basis), rng.choice(local_basis)) for _ in range(10)
            ):
                direct = [F(0), F(0)]
                factored = [F(0), F(0)]
                for l, m in product(range(2), repeat=2):
                    entry = complex_primitive(d, -l, m, x, y, a, b)
                    # Direct sixteen primitive contributions from the two block maps.
                    for p, q in product(range(2), repeat=2):
                        for z in range(2):
                            direct[z] += ell[l][p] * em[m][q] * k[p][q] * entry[z]
                    for z in range(2):
                        factored[z] += d*d*leff[l]*meff[m]*entry[z]
                assert direct == factored
                tests += 1
        results.append({"d": d, "spectator_matrix": k, "gaussian_rational_entries": tests})
    return results


def a2_gauge(vector, inverse=False):
    alice = (F(2, 3), -F(1, 3)) if inverse else (F(2), F(1))
    bob = (F(2), F(1)) if inverse else (F(2, 3), -F(1, 3))
    result = {}
    for (i, j, k, l), value in vector.items():
        for (scale_a, (p, r)), (scale_b, (q, s)) in product(
            zip(alice, ((i, k), (k, i)), strict=True),
            zip(bob, ((j, l), (l, j)), strict=True),
        ):
            add_scaled(result, {(p, q, r, s): value}, scale_a*scale_b)
    return result


def gauge_witness_pins(d, v):
    """Check the exact change of variables on both original negative witnesses."""
    block_u = {(i, i, k, k): F(1) for i, k in product(range(d), repeat=2)}
    assert a2_gauge(block_u) == block_u
    block_v = {(i, j, k, k): z for (i, j), z in v.items() for k in range(d) if z}
    block_w = dict(block_u)
    add_scaled(block_w, block_v, F(-1))
    v_pre, w_pre = a2_gauge(block_v, inverse=True), a2_gauge(block_w, inverse=True)
    total = dict(v_pre)
    add_scaled(total, w_pre, F(1))
    assert total == block_u
    assert a2_gauge(v_pre) == block_v and a2_gauge(w_pre) == block_w

    # G=diag(2,1,...) in a genuinely noncovariant one-copy gauge.
    def b2_gauge(vector, inverse=False):
        return { (i, j): z*(F(2 if i == 0 else 1, 2 if j == 0 else 1))**(-1 if inverse else 1)
                 for (i, j), z in vector.items() if z }

    u = {(i, i): F(1) for i in range(d)}
    assert b2_gauge(u) == u
    sparse_v = {key: z for key, z in v.items() if z}
    w = dict(u)
    add_scaled(w, sparse_v, F(-1))
    v_pre, w_pre = b2_gauge(sparse_v, inverse=True), b2_gauge(w, inverse=True)
    total = dict(v_pre)
    add_scaled(total, w_pre, F(1))
    assert total == u
    assert b2_gauge(v_pre) == sparse_v and b2_gauge(w_pre) == w


def candidate_alpha_pins():
    """Exact weak-NPT and distillable-side pins on admissible tensor-product maps."""
    pins = []
    for d in range(2, 8):
        k = spectator_matrix(d)
        alphas = (-F(51, 100),) if d == 2 else (-F(51, 100), -F(1, 2), -F(1, d)-F(1, 184))
        for alpha in alphas:
            # At the PPT boundary each selected alpha is still on the NPT side.
            assert 1 + d*alpha < 0
            beta = -(d-1) * alpha / (1 + alpha)
            assert beta > 0 and 1+d*beta > 0
            # L=Delta-T and M=Delta+beta*id are both CP and produce the required alpha.
            assert -beta/(d-1+beta) == alpha
            if d <= 6:
                lam = F(1)
                z = 1 + F(d-lam, d*lam-1)
                x = z / (1 + (1-lam)*z)
                v = {key: x if key == (0, 0) else 1-x if key == (1, 1)
                     else F(key[0] == key[1], 2) for key in product(range(d), repeat=2)}
                a, b = ({key: F(key == e) for key in v} for e in ((1, 0), (0, 1)))
                omega = sum(c * w for c, w in zip(omega_coefficients(d, (v, a, b)),
                                                   (1, 1, beta, beta), strict=True))
            else:
                vectors = source_vectors("d7_omega_ppt_witness.json")
                v = vectors[0]
                coefficients = omega_coefficients(7, vectors)
                omega = sum(c * w for c, w in zip(coefficients, (1, 1, beta, beta), strict=True))
            assert omega < 0
            # Raw globally factorized C is a valid A1 pair. Its spectator uses the same CP maps.
            spectator = k[0][0] - k[1][0] + beta * (k[0][1] - k[1][1])
            assert spectator == (d-1)*(d+beta) > 0
            lifted = spectator * omega
            assert lifted < 0
            gauge_witness_pins(d, v)
            pins.append({"d": d, "alpha": alpha, "one_copy_margin": omega,
                         "spectator_factor": spectator, "two_copy_margin": lifted,
                         "a2_and_b2_gauged_negative_margins": (lifted, omega)})
    # Explicit rank-two partial-transpose expectation at alpha=-51/100 and any k.
    assert all((F(1, 2) - F(51, 100)) * F(49, 100)**(k-1) < 0 for k in range(1, 5))
    return pins


def nonconvexity_pins():
    """PPT feasible factors with Q=J for which both averaging shortcuts fail."""
    records = []
    for d in (3, 4, 5, 6, 7):
        t, b, c = F(1, d), F(1), F(1)
        # Min eigenvalue tests for J_L,J_L^PT,J_M,J_M^PT; Q=J_C.
        assert min(1-t, 1-d*t, b, b+d*c, b-c) == 0
        a = d-t+c
        assert a - d*t*c > 0
        f_before, f_after = -t*c, F(0)
        # For U=diag(-1,+1,...), each individual average annihilates E_01.
        # The two paired channels preserve F, but the average local maps do not.
        lr = (1, 1, -t, t)
        mr = (b+c, b+c, c, -c)
        det_l = lr[0]*lr[3] - lr[1]*lr[2]
        det_m = mr[0]*mr[3] - mr[1]*mr[2]
        # Restrict realignment of the mean to the same two Choi coordinates.
        product_minor = det_l * det_m / 4
        assert f_before < f_after and product_minor != 0
        records.append({"d": d, "target_F_entry": f_before, "local_average_F_entry": f_after,
                        "mean_joint_choi_realignment_minor": product_minor})
    return records


def b2_symmetry_breaking_pins():
    """Exclude a true nongauge family on exact CP intervals in d=3 through 7."""
    records = []
    lam = F(3, 5)
    for d in range(3, 8):
        z = 1 + (d-lam)/(d*lam-1)
        x = z/(1+(1-lam)*z)
        if d <= 6:
            v = {key: x if key == (0, 0) else 1-x if key == (1, 1)
                 else F(key[0] == key[1], 2) for key in product(range(d), repeat=2)}
            y, z = ({key: F(key == e) for key in v} for e in ((1, 0), (0, 1)))
            vectors = v, y, z
        else:
            vectors = source_vectors("d7_omega_ppt_witness.json")
        lookup = {key: omega_coefficients(d, vectors, *key)
                  for key in product((False, True), repeat=2)}
        for alpha in (-F(1, 2), -F(1, d)-F(1, 184)):
            beta = -alpha * (d-lam)/(lam+alpha)
            assert beta > 0 and -lam*beta/(d-lam+beta) == alpha
            evaluations = {
                key: sum(a*b for a, b in zip(coef, (1, lam, beta, lam*beta), strict=True))
                for key, coef in lookup.items()
            }
            c = evaluations[False, False]
            l = evaluations[True, False] - evaluations[False, True]
            q = -evaluations[True, True]
            cap = 1/(1+d*beta)
            bernstein = (c, c + cap*l/2, c + cap*l + cap*cap*q)
            assert max(bernstein) < 0
            for fraction in (F(1, 4), F(1, 2), F(1)):
                epsilon = cap * fraction
                eigs = {1+epsilon-lam*(1+epsilon*s)*f
                        for s, f in product((-1, 1), repeat=2)}
                assert len(eigs) == 4 and min(eigs) > 0
                assert 1-epsilon*(1+d*beta) >= 0
            records.append({"d": d, "alpha": alpha, "beta": beta,
                            "epsilon_maximum": cap, "negative_margin_bernstein": bernstein})
        c, l, q = (
            (a+lam*b, c+lam*e) for a, b, c, e in (
                lookup[False, False],
                tuple(a-b for a, b in zip(lookup[True, False], lookup[False, True], strict=True)),
                tuple(-a for a in lookup[True, True]),
            )
        )
        lo = (d-lam)/(d*lam-1)
        hi = F(1, 2)*(d-lam)/(lam-F(1, 2))
        signs = []
        for j in range(3):
            def value(beta):
                s = 1+d*beta
                return s*s*(c[0]+beta*c[1]) + F(j, 2)*s*(l[0]+beta*l[1]) + int(j==2)*(q[0]+beta*q[1])

            def derivative(beta):
                s = 1+d*beta
                return (2*d*s*(c[0]+beta*c[1]) + s*s*c[1]
                        + F(j, 2)*(d*(l[0]+beta*l[1])+s*l[1]) + int(j==2)*q[1])

            span = (hi-lo)/3
            signs.append((value(lo), value(lo)+span*derivative(lo),
                          value(hi)-span*derivative(hi), value(hi)))
        assert max(max(row) for row in signs) < 0
        records.append({"d": d, "closed_beta_interval": (lo, hi),
                        "scaled_margin_double_bernstein": signs})
    return records


def block_swap(vector, alice, bob):
    return {
        (k if alice else i, l if bob else j, i if alice else k, j if bob else l): z
        for (i, j, k, l), z in vector.items()
    }


def interval_bernstein(coefficients, lo, hi):
    """Convert exact power coefficients to Bernstein coefficients over [lo, hi]."""
    degree = len(coefficients) - 1
    power = [
        (hi-lo)**i * sum(coefficients[j]*comb(j, i)*lo**(j-i) for j in range(i, degree+1))
        for i in range(degree+1)
    ]
    return tuple(
        sum(F(comb(k, i), comb(degree, i))*power[i] for i in range(k+1))
        for k in range(degree+1)
    )


def swap_projection_spectrum_pin():
    """Verify ranks and overlaps in the S4 modules that separate this A2 family."""
    identity = tuple(range(4))
    pairings = (
        frozenset((frozenset((0, 1)), frozenset((2, 3)))),
        frozenset((frozenset((0, 2)), frozenset((1, 3)))),
        frozenset((frozenset((0, 3)), frozenset((1, 2)))),
    )

    def transposition(x, y):
        return tuple(y if i == x else x if i == y else i for i in identity)

    def compose(x, y):
        return tuple(x[i] for i in y)

    def character(p):
        permutation_sign = (-1)**sum(p[i] > p[j] for i in identity for j in range(i+1, 4))
        fixed_pairings = sum(
            frozenset(frozenset(p[i] for i in pair) for pair in pairing) == pairing
            for pairing in pairings
        )
        fixed_points = sum(a == b for a, b in enumerate(p))
        return (1, fixed_pairings-1, permutation_sign*(fixed_points-1))

    a, b = transposition(0, 2), transposition(1, 3)
    c, d = transposition(1, 2), transposition(0, 3)
    p = tuple(zip((identity, a, b, compose(a, b)), (1, -1, -1, 1), strict=True))
    q = tuple(zip((identity, c, d, compose(c, d)), (1, -1, -1, 1), strict=True))
    ranks = lambda projector: tuple(sum(F(s*character(g)[i], 4) for g, s in projector) for i in range(3))
    overlap = tuple(
        sum(F(s*t*character(compose(g, h))[i], 16) for (g, s), (h, t) in product(p, q))
        for i in range(3)
    )
    assert ranks(p) == ranks(q) == (0, 1, 1)
    assert overlap == (F(0), F(1, 4), F(0))
    return {"partitions": ("4", "22", "211"), "ranks": ranks(p), "squared_overlaps": overlap}


def a2_paired_perturbation_pins():
    """Test explicit copy-swap perturbations on the untwirled two-copy target."""
    records = []
    for d in range(3, 8):
        vs = (4, -2) + (1,) * (d-2)
        # Integer input coordinates are twice those of the actual witness.
        v = {(i, i, k, k): vs[i] for i, k in product(range(d), repeat=2)}
        w = {key: 2-z for key, z in v.items()}
        top = tuple((1, 0, 0, k) for k in range(d))
        bot = tuple((0, 1, 0, k) for k in range(d))

        def rayleigh(x, y, a, b):
            coefficients = [0, 0, 0]
            for (r0, r1, r2, r3), (c0, c1, c2, c3) in product(x, y):
                scale = x[r0, r1, r2, r3] * y[c0, c1, c2, c3]
                for (a0, a1, a2, a3), (b0, b1, b2, b3) in product(a, b):
                    left = (elementary(d, 0, r0, c0, a0, b0) - elementary(d, -1, r0, c0, a0, b0)) * (
                        elementary(d, 0, r2, c2, a2, b2) - elementary(d, -1, r2, c2, a2, b2)
                    )
                    if left:
                        m0 = elementary(d, 0, r1, c1, a1, b1)
                        m1 = elementary(d, 1, r1, c1, a1, b1)
                        n0 = elementary(d, 0, r3, c3, a3, b3)
                        n1 = elementary(d, 1, r3, c3, a3, b3)
                        coefficients[0] += scale*left*m0*n0
                        coefficients[1] += scale*left*(m0*n1+m1*n0)
                        coefficients[2] += scale*left*m1*n1
            return tuple(F(z, 4) for z in coefficients)

        coefficients = {}
        for key in product((False, True), repeat=2):
            sv, sw = block_swap(v, *key), block_swap(w, *key)
            cross = rayleigh(sv, sw, top, bot)
            assert cross == rayleigh(sw, sv, bot, top)
            coefficients[key] = tuple(a+b+2*c for a, b, c in zip(
                rayleigh(sw, sw, top, top), rayleigh(sv, sv, bot, bot), cross, strict=True
            ))
        for alpha in (-F(1, 2), -F(1, d)-F(1, 184)):
            beta = -alpha*(d-1)/(1+alpha)
            values = {key: sum(z*beta**i for i, z in enumerate(poly))
                      for key, poly in coefficients.items()}
            cap = 1/(1+d*beta)**2
            c, l, q = values[False, False], values[True, False]-values[False, True], -values[True, True]
            signs = (c, c+cap*l/2, c+cap*l+cap*cap*q)
            assert max(signs) < 0
            records.append({"d": d, "alpha": alpha, "beta": beta, "epsilon_maximum": cap,
                            "negative_block_margin_bernstein": signs})
        c = coefficients[False, False]
        l = tuple(a-b for a, b in zip(coefficients[True, False], coefficients[False, True], strict=True))
        q = tuple(-a for a in coefficients[True, True])
        all_signs = []
        for j in range(3):
            polynomial = [F(0)] * 7
            for i in range(3):
                for k in range(5):
                    polynomial[i+k] += c[i]*comb(4, k)*d**k
                for k in range(3):
                    polynomial[i+k] += F(j, 2)*l[i]*comb(2, k)*d**k
                polynomial[i] += int(j==2)*q[i]
            all_signs.append(interval_bernstein(polynomial, F(1), F(d-1)))
        assert max(max(row) for row in all_signs) < 0
        records.append({"d": d, "closed_beta_interval": (F(1), F(d-1)),
                        "scaled_block_margin_double_bernstein": all_signs})
    return records


def relaxed_conclusion_pins():
    cutoffs = (F(7, 10), F(4, 5), F(99, 100))
    # Avoid evaluating the irrational Bell constant numerically.
    assert all(c < 1 and 4*c-1 > 0 and (4*c-1)**2 > 2 for c in cutoffs)
    return cutoffs


def rank_one_shear(vector, rank_one_side, inverse=False):
    """Apply a paired elementary shear fixing the unnormalized entangled input."""
    result = dict(vector)
    moves = ((rank_one_side, 1, 0, 1), (1-rank_one_side, 0, 1, -1))
    sign = -1 if inverse else 1
    for axis, source, target, scale in moves:
        for key, value in tuple(result.items()):
            if key[axis] == source:
                new_key = key[:axis] + (target,) + key[axis+1:]
                add_scaled(result, {new_key: value}, F(sign*scale))
    return result


def rank_one_local_factor_pins():
    records = []
    r = F(7, 5)
    for d in range(2, 8):
        alphas = (-F(51, 100), -F(1, d)-F(1, 184))
        for copies in (1, 2):
            u = {
                tuple(index for x in indices for index in (x, x)): F(1)
                for indices in product(range(d), repeat=copies)
            }
            for side in (0, 1):
                v = {key: z for key, z in u.items() if key[side] == 0}
                w = {key: z for key, z in u.items() if key[side] != 0}
                assert rank_one_shear(u, side) == u
                v_pre = rank_one_shear(v, side, inverse=True)
                w_pre = rank_one_shear(w, side, inverse=True)
                assert rank_one_shear(v_pre, side) == v and rank_one_shear(w_pre, side) == w
                total = dict(v_pre)
                add_scaled(total, w_pre, F(1))
                assert total == u
                top = ((0, 1) if side == 0 else (1, 0)) + (0, 1)*(copies-1)
                bot = ((1, 0) if side == 0 else (0, 1)) + (0, 1)*(copies-1)
                for alpha in alphas:
                    denominator = d*d+d*alpha

                    def state_entry(a, b):
                        return r * prod(
                            (int(a[k:k+2] == b[k:k+2])
                             + alpha*int(a[k:k+2] == b[k:k+2][::-1])) / denominator
                            for k in range(0, 2*copies, 2)
                        )

                    top_entry = int(top[side] != 0) * state_entry(top, top)
                    bot_entry = int(bot[side] == 0) * state_entry(bot, bot)
                    cross = int(top[side] == 0 and bot[side] != 0) * state_entry(top, bot)
                    assert top_entry == bot_entry == 0 and cross == state_entry(bot, top)
                    margin = top_entry + bot_entry + 2*cross
                    assert margin == 2*r*alpha/denominator**copies < 0
                    records.append({"d": d, "copies": copies, "rank_one_side": side,
                                    "alpha": alpha, "normalization": r, "negative_margin": margin})
        # Product fallback with sigma=I/d tensor I/d and an arbitrary nonnormal input v.
        v = {(0, 1): F(1)}
        w = {(i, i): F(1) for i in range(d)} | {(0, 1): F(-1)}
        x, y = {0: F(1)}, {0: F(1), 1: F(-1)}

        def trace_outer(left, right, test_left, test_right):
            return sum(
                l*r0*test_left.get(a, 0)*test_right.get(c, 0)
                for (a, b), l in left.items() for (c, e), r0 in right.items() if b == e
            )

        slices = (trace_outer(w, w, x, x), trace_outer(v, v, y, y), trace_outer(v, w, x, y))
        assert slices == (2, 1, -2)
        assert r*(slices[0]+slices[1]+2*slices[2])/(d*d) == -r/(d*d)
        # General-state witness on W = (2/3) id + (1/4) Delta, testing Bob at e1.
        y = {1: F(1)}

        def general_state_slice(left, right, a, b):
            return (F(2, 3)*left.get((a, 1), 0)*right.get((b, 1), 0)
                    + F(1, 4)*trace_outer(left, right, {a: F(1)}, {b: F(1)}))

        top, bottom, cross = (general_state_slice(w, w, 0, 0),
                              general_state_slice(v, v, 1, 1),
                              general_state_slice(v, w, 0, 1))
        assert bottom == 0 < cross
        scale = (top+1)/(2*cross)
        assert top-2*scale*cross == -1
    return records


def dominant_step(weight, increment, index):
    new_weight = weight[:index] + (weight[index] + increment,) + weight[index + 1:]
    if index and new_weight[index - 1] < new_weight[index]:
        return
    if index + 1 < len(weight) and new_weight[index] < new_weight[index + 1]:
        return
    return new_weight


def block_multiplicities(d, plus, minus):
    """Count finite-dimension mixed tensor irreducibles by defining/dual Pieri steps."""
    multiplicities = Counter({(0,) * d: 1})
    for increment in [1] * plus + [-1] * minus:
        next_multiplicities = Counter()
        for weight, count in multiplicities.items():
            for index in range(d):
                next_weight = dominant_step(weight, increment, index)
                if next_weight is not None:
                    next_multiplicities[next_weight] += count
        multiplicities = next_multiplicities
    return multiplicities


def weyl_dimension(weight):
    value = prod(
        F(weight[i] - weight[j] + j - i, j - i)
        for j in range(len(weight))
        for i in range(j)
    )
    assert value.denominator == 1 and value > 0
    return value.numerator


def multiset_words(counts, length):
    if length == 0:
        yield ()
        return
    for index, count in enumerate(counts):
        if count:
            remaining = counts[:index] + (count-1,) + counts[index+1:]
            for tail in multiset_words(remaining, length-1):
                yield (index,) + tail


def weight_basis(weight, plus, minus):
    for pos in product(range(len(weight)), repeat=plus):
        counts = tuple(pos.count(i) - w for i, w in enumerate(weight))
        if min(counts) >= 0:
            for neg in multiset_words(counts, minus):
                yield pos + neg


def add_scaled(target, source, scale):
    for key, value in source.items():
        new = target.get(key, F(0)) + scale*value
        if new:
            target[key] = new
        else:
            target.pop(key, None)


def highest_weight_basis(weight, plus, minus):
    """Return the nullspace basis in sparse row form with identity on free rows."""
    coordinates = list(weight_basis(weight, plus, minus))
    constraints = {}
    for col, word in enumerate(coordinates):
        for slot, symbol in enumerate(word):
            positive = slot < plus
            root = symbol-1 if positive else symbol
            if 0 <= root < len(weight)-1:
                new_symbol = symbol-1 if positive else symbol+1
                target = word[:slot] + (new_symbol,) + word[slot+1:]
                constraints.setdefault((root, target), {})[col] = F(1 if positive else -1)
    pivots = {}
    for equation in sorted(constraints.values(), key=len):
        while equation:
            first = min(equation)
            if first not in pivots:
                scale = equation[first]
                pivots[first] = {key: value/scale for key, value in equation.items() if key != first}
                break
            scale = equation.pop(first)
            add_scaled(equation, pivots[first], -scale)
    rows = {}
    free = []
    for i in reversed(range(len(coordinates))):
        if i not in pivots:
            rows[i] = {len(free): F(1)}
            free.append(coordinates[i])
        else:
            rows[i] = {}
            for j, value in pivots[i].items():
                add_scaled(rows[i], rows[j], -value)
    return {word: rows[i] for i, word in enumerate(coordinates)}, free


def reduced_generator_pins(d, multiplicities):
    """Construct an actual maximum-order pure-rational block and test two generators."""
    weight = (0,) * (d-2) + (-1, -3)
    rows, free = highest_weight_basis(weight, 2, 6)
    assert len(free) == multiplicities[weight] == max(multiplicities.values())
    swap = []
    contraction = []
    for word in free:
        swap.append(rows[(word[1], word[0]) + word[2:]])
        contraction.append({})
        if word[1] == word[2]:
            for i in range(d):
                add_scaled(contraction[-1], rows[(word[0], i, i) + word[3:]], F(1))
    assert any(contraction)
    for operator, power in ((swap, None), (contraction, d)):
        for i, row in enumerate(operator):
            square = {}
            for j, value in row.items():
                add_scaled(square, operator[j], value)
            expected = {i: F(1)} if power is None else {j: power*v for j, v in row.items()}
            assert square == expected
    return {
        "weight": weight,
        "ambient_weight_space_dimension": len(rows),
        "block_order": len(free),
        "swap_nonzero_entries": sum(map(len, swap)),
        "contraction_nonzero_entries": sum(map(len, contraction)),
    }


def a2_block_dimensions():
    data = {}
    for d in range(3, 8):
        blocks = {}
        for plus, minus in ((0, 4), (2, 2), (2, 6)):
            counts = block_multiplicities(d, plus, minus)
            assert sum(weyl_dimension(w) * c for w, c in counts.items()) == d**(plus+minus)
            assert {
                tuple(-x for x in reversed(w)): c for w, c in counts.items()
            } == block_multiplicities(d, minus, plus)
            blocks[f"{plus}+{minus}"] = {
                "irreducibles": len(counts),
                "max_order": max(counts.values()),
                "commutant_dimension": sum(c*c for c in counts.values()),
                "labels": [{"weight": w, "multiplicity": c, "weyl_dimension": weyl_dimension(w)}
                           for w, c in sorted(counts.items())],
            }
            if (plus, minus) == (2, 6):
                blocks[f"{plus}+{minus}"]["maximum_order_generator_pins"] = (
                    reduced_generator_pins(d, counts)
                )
        outputs = {tuple(x["weight"]) for x in blocks["0+4"]["labels"]}
        choi = {tuple(x["weight"]) for x in blocks["2+6"]["labels"]}
        assert outputs <= choi
        data[str(d)] = blocks
    return data


def main():
    if not __debug__:
        raise SystemExit("Run without Python's optimization flag to enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--a2-only", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.a2_only:
        result = {"a2_blocks": a2_block_dimensions(),
                  "a2_paired_perturbation": a2_paired_perturbation_pins(),
                  "a2_paired_projection_spectrum": swap_projection_spectrum_pin()}
        for d, blocks in result["a2_blocks"].items():
            print(f"A2 d={d}: maximum Schur multiplicity order {blocks['2+6']['max_order']}")
    else:
        result = {
            "a1_complex_contraction": a1_random_pins(),
            "a1_stage6_interval_witnesses": one_copy_witnesses(),
            "a1_alpha_pins": candidate_alpha_pins(),
            "b2_nonconvexity": nonconvexity_pins(),
            "b2_nongauge_symmetry_breaking": b2_symmetry_breaking_pins(),
            "b1_relaxed_conclusion_cutoffs": relaxed_conclusion_pins(),
            "rank_one_local_factor_obstruction": rank_one_local_factor_pins(),
            "distillable_boundary_rank2": "-1/100 at k=1; negative through k=4",
        }
        for item in result["a1_alpha_pins"]:
            print(f"A1 d={item['d']} alpha={item['alpha']}: exact two-copy margin {item['two_copy_margin']}")
        print("Stage 6 interval signs, Gaussian-rational A1 contraction, B2 exact intervals, and boundary regression passed.")
    if args.output:
        args.output.write_text(json.dumps(result, indent=2, default=str) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
