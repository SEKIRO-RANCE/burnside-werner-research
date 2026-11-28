"""Compute a rational dimension threshold and a rational Fam2 witness for any c below c*."""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import sys

TRACK = Path(__file__).resolve().parents[1]
PROJECT = TRACK.parents[1]
sys.path.insert(0,str(PROJECT/"stage11/asymptotic_lean/scripts"))
from algebraic_limit import algebraic_point, derive_upper, lift_finite
from family_minors import FAM2, compressed_blocks, scaled_family, sp
from solve_covariant_frontier import exact_blocks, model, verify_primal


def interval_eval(element, interval):
    lo = hi = F(0)
    left,right = interval
    for c in element.to_list():
        ends = lo*left,lo*right,hi*left,hi*right
        lo,hi = F(str(c))+min(ends), F(str(c))+max(ends)
    return lo,hi


def refine_root(interval):
    a,b = interval
    m = (a+b)/2
    v = 3*m**6+4*m**4+20*m*m-4
    assert v
    return (m,b) if v < 0 else (a,m)


def positive_bound(element, interval):
    while True:
        lo,hi = interval_eval(element,interval)
        assert hi > 0
        if lo > 0:
            return lo
        interval = refine_root(interval)


def polynomial_matrix_bound(field,at_limit,interval):
    u,j,p,variables = scaled_family()
    ring = field.poly_ring("v")
    v, = ring.gens
    ground = ring.ring.ground_new
    search = [v**3,*[ground(c) for c in at_limit]]
    for idx,q in enumerate(FAM2[1:],start=2):
        search[idx] += v*ground(field.convert(q)-at_limit[idx-1])

    def l1(exp):
        polynomial = ring.zero
        for powers,c in sp.Poly(sp.expand(u*exp),u,*variables,domain=sp.QQ).terms():
            term = ground(field.from_sympy(c))
            for base,k in zip(search,powers,strict=True):
                if k:
                    term *= base**k
            polynomial += term
        bounds = [max(map(abs,interval_eval(a,interval))) for a in polynomial.values()]
        return sum(bounds,F(0))

    return [(label, [[l1(matrix[i,j]) for j in range(matrix.cols)] for i in range(matrix.rows)])
            for label,matrix in compressed_blocks(u,j,p)]


def threshold(c):
    derive_upper()
    field, apex, poly, root_interval = algebraic_point()
    if not c < root_interval[1] or (c > root_interval[0] and 3*c**6+4*c**4+20*c*c-4 >= 0):
        raise ValueError("The threshold must be strictly below the positive sextic root")
    while root_interval[0] <= c:
        root_interval = refine_root(root_interval)
    assert positive_bound(field.convert(2)-apex[1],root_interval) > 0
    assert root_interval[1] < 1 and 0 < FAM2[1] < 2
    records = lift_finite(field,apex,root_interval)
    bounds = polynomial_matrix_bound(field,apex,root_interval)
    epsilon = min(F(1,16),(root_interval[0]-c)/6)
    blocks = []
    for (label,entry_norms),record in zip(bounds,records,strict=True):
        assert label == (record["kind"],record["representative"],record["mode"])
        selected = []
        valuation = 0
        leading = field.one
        minors = []
        for pivot in record["pivots"]:
            selected.append(pivot["index"])
            valuation += pivot["pivot_valuation"]
            a = field.zero
            for coef in pivot["coefficient_descending"]:
                a = a*field.unit+field.convert(F(coef))
            leading *= a
            bound = F(1)
            for i in selected:
                bound *= sum(entry_norms[i][j] for j in selected)
            lower = positive_bound(leading,root_interval)
            assert bound >= lower > 0
            epsilon = min(epsilon,lower/(2*bound))
            minors.append(dict(valuation=valuation,leading_lower=str(lower),coeff_l1_upper=str(bound)))
        blocks.append(dict(label=label,order=len(selected),minors=minors))
    exponent = epsilon.denominator.bit_length()-epsilon.numerator.bit_length()
    if F(1,2**exponent) > epsilon:
        exponent += 1
    epsilon = F(1,2**exponent)
    dimension_power = max(20,6*exponent)
    dimension = 2**dimension_power
    print("EXACT_THRESHOLD", c, "epsilon_power", exponent, "dimension_power",dimension_power,flush=True)
    return dict(target=str(c),epsilon=str(epsilon),dimension=str(dimension),dimension_power=dimension_power,
                sextic_isolating_interval=[str(a) for a in root_interval],blocks=blocks),apex


def describe_witness(c,d,threshold,apex):
    assert d >= int(threshold["dimension"])
    model_data = model()
    blocks = exact_blocks(model_data,d)
    root_interval = tuple(map(F,threshold["sextic_isolating_interval"]))
    v_lo,v_hi = F(0),F(1)
    bits = 0
    while True:
        for _ in range(32):
            root_interval = refine_root(root_interval)
            v_mid = (v_lo+v_hi)/2
            s = v_mid**6*d
            if s == 1:
                v_lo = v_hi = v_mid
            elif s < 1:
                v_lo = v_mid
            else:
                v_hi = v_mid
        bits += 32
        v = (v_lo+v_hi)/2
        if not v:
            continue
        approx = [sum(interval_eval(a,root_interval))/2 for a in apex]
        theta = approx[0]
        C,A,B,E,Fp,G,H,I,K,L,M,N = [(1-v)*a+v*b for a,b in zip(approx[1:],FAM2[1:],strict=True)]
        c0 = C/v**3
        q = [A,B,E/d,Fp/d,c0+G,None,None,None,None,None,None,H,I,-theta*c0+K,L/d,M,N/d]
        q[9] = -(q[3]+q[12]+q[13])/d
        q[10] = -(q[4]+q[14]+q[15])/d
        q[7] = -(q[2]+q[11]+q[14])/d
        q[5] = -(q[0]+q[7]+q[10])/d
        q[8] = q[9]+(q[13]-q[16])/d
        q[6] = -(q[1]+q[8]+q[9])/d
        denom = d-theta+c0
        try:
            cert = verify_primal(model_data,blocks,d,theta,c0/denom,[q[k]/denom for k in model_data[2]])
        except AssertionError:
            continue
        w = -F(cert["alpha"])
        if c >= 0 and d*w*w < c*c:
            continue
        print("EXACT_RATIONAL_LOWER",c,"d",d,"bits",bits,flush=True)
        return cert


if __name__ == "__main__":
    if hasattr(sys,"set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target",type=F)
    parser.add_argument("output",type=Path)
    parser.add_argument("--witness",action="store_true")
    args = parser.parse_args()
    data,apex = threshold(args.target)
    if args.witness:
        data["witness"] = describe_witness(args.target,int(data["dimension"]),data,apex)
    args.output.write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")


