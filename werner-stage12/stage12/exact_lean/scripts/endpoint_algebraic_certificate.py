"""Verify a finite covariant optimum over an ordered algebraic number field."""
import argparse
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import sys

import sympy as sp

TRACK = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TRACK.parents[1] / "stage9/const_gap/scripts"))
from solve_covariant_frontier import exact_blocks, model


def fsum(values, field):
    return sum(values, field.zero)


class OrderedAlgebraic:
    def __init__(self, coefficients, interval):
        x = sp.Symbol("w")
        self.polynomial = sp.Poly.from_list(list(reversed(coefficients)),x,domain=sp.QQ)
        assert self.polynomial.is_irreducible
        assert self.polynomial.count_roots(*interval) == 1
        self.interval = tuple(map(F,self.polynomial.refine_root(*interval,eps=sp.Rational(1,10**120))))
        self.field = sp.QQ.alg_field_from_poly(self.polynomial,"w")
        self.root = self.field.unit

    def constant(self, a):
        a = F(a)
        return self.field.convert(sp.Rational(a.numerator,a.denominator))

    def sign(self, element):
        if not element:
            return 0
        lower, upper = self.interval
        lo = hi = F(0)
        for coefficient in element.to_list():
            p = F(coefficient.numerator,coefficient.denominator)
            corners = lo*lower,lo*upper,hi*lower,hi*upper
            lo,hi = p+min(corners),p+max(corners)
        assert lo > 0 or hi < 0, (lo,hi)
        return 1 if lo>0 else -1

    def read(self, data):
        v = self.field.zero
        for c in data:
            v = v*self.root + self.constant(c)
        return v

    def relation(self, coefficients):
        return -self.read(reversed(coefficients[1:]))/self.constant(coefficients[0])


def encode(value):
    return [str(a) for a in value.to_list()]


def dot(row, vector, K):
    return fsum((a*b for a,b in zip(row,vector,strict=True) if a and b),K)


def rank_psd(A, alg, label):
    A = [row[:] for row in A]
    rank = 0
    while A:
        assert all(A[i][j] == A[j][i] for i,j in product(range(len(A)),repeat=2)), label
        signs = [alg.sign(A[i][i]) for i in range(len(A))]
        assert min(signs) >= 0, (label,rank,"negative diagonal",signs)
        if max(signs) == 0:
            assert all(not a for row in A for a in row), (label,rank,"nonzero entries with zero diagonal")
            break
        pivot = signs.index(1)
        inv = alg.field.one/A[pivot][pivot]
        keep = [i for i in range(len(A)) if i != pivot]
        A = [[A[i][j]-A[i][pivot]*A[pivot][j]*inv for j in keep] for i in keep]
        rank += 1
    return rank


def solve_affine(rows, preferred, K):
    rows = [r[:] for r in rows]
    chosen = []
    for j in range(len(preferred)):
        lead = next((i for i in range(len(chosen),len(rows)) if rows[i][j]),None)
        if lead is None:
            continue
        k = len(chosen)
        rows[k],rows[lead] = rows[lead],rows[k]
        p = rows[k][j]
        rows[k] = [a/p for a in rows[k]]
        for i in range(k+1,len(rows)):
            if rows[i][j]:
                q = rows[i][j]
                rows[i] = [v-q*u for v,u in zip(rows[i],rows[k],strict=True)]
        chosen.append(j)
    assert all(not row[-1] for row in rows[len(chosen):]), ("inconsistent",chosen)
    answer = preferred[:]
    for j,row in reversed(list(zip(chosen,rows))):
        answer[j] = row[-1]-dot(row[j+1:-1],answer[j+1:],K)
    return answer,len(chosen)


def coordinates_from_ratio(d,t,alg):
    K,w = alg.field,alg.root
    D = alg.constant(d)
    c = w*(D-t)/(t-w)
    x = K.one/(D-t+c)
    return [x,t*x,c*x,w],c


def load_design(symbolic,d,alg):
    result = []
    for kind,rep,mode,n,rows in exact_blocks(symbolic,d):
        result.append(((kind,rep,mode),n,
                       [[alg.constant(a) for a in row] for row in rows]))
    return result


def reconstruct_kernels(data,alg):
    K = alg.field
    for item in data["blocks"]:
        block = tuple(item["label"])
        n = item["n"]
        pivots = item["range_pivots"]
        cols = []
        positions = []
        for j,r in zip(item["kernel_pivots"],item["relations"],strict=True):
            if any(c is None for c in r):
                continue
            v = [K.zero]*n
            v[j] = K.one
            for i,a in zip(pivots,r,strict=True):
                v[i] = alg.relation(a)
            cols.append(v)
            positions.append(j)
        yield block,(cols,positions)


def exact_kernels(design, coordinates, K):
    for label,n,entries in design:
        if label[1] >= 2:
            continue
        values = [dot(row,coordinates,K) for row in entries]
        A = [values[i*n:(i+1)*n] for i in range(n)]
        pivots = []
        for j in range(n):
            lead = next((i for i in range(len(pivots),n) if A[i][j]),None)
            if lead is None:
                continue
            k = len(pivots)
            A[k],A[lead] = A[lead],A[k]
            inv = K.one/A[k][j]
            A[k] = [a*inv for a in A[k]]
            for i in range(n):
                if i != k and A[i][j]:
                    q = A[i][j]
                    A[i] = [v-q*u for v,u in zip(A[i],A[k],strict=True)]
            pivots.append(j)
        nonpivots = [i for i in range(n) if i not in pivots]
        columns = []
        for v in nonpivots:
            q = [K.zero]*n
            q[v] = K.one
            for j,B in zip(pivots,A):
                q[j] = -B[v]
            columns.append(q)
        assert not any(dot(row,q,K) for q in columns for row in
                       (values[i*n:(i+1)*n] for i in range(n)))
        yield label, (columns,nonpivots)

def synthesize(symbolic,field_data,kernel_data,precise,bracket):
    d = field_data["d"]
    lo,hi = -F(bracket["primal"]["alpha"]),F(bracket["w_upper"])
    alg = OrderedAlgebraic(field_data["w_polynomial"],(lo,hi))
    field,w = alg.field,alg.root
    t = alg.relation(field_data["relations"]["ratio"]["w"])
    J,c = coordinates_from_ratio(d,t,alg)
    assert alg.sign(J[0]) == 1 and alg.sign(c) == 1 and alg.sign(t) == 1 and alg.sign(field.one-t) == 1
    design = load_design(symbolic,d,alg)
    kernel = dict(reconstruct_kernels(kernel_data,alg))
    constraints = []
    for label,n,rows in design:
        for v in kernel.get(label,([],[]))[0]:
            for i in range(n):
                r = [dot([rows[i*n+j][k] for j in range(n)],v,field) for k in range(len(rows[0]))]
                constraints.append([*r[4:],-dot(r[:4],J,field)])
    approx_x = F(bracket["primal"]["j_coefficients"][0])
    guess = [alg.constant((F(p)*approx_x).limit_denominator(10**15)) for p in precise["estimates"][3:]]
    p,primal_rank = solve_affine(constraints,guess,field)
    print("PRIMAL_AFFINE_RANK",d,primal_rank,flush=True)
    ranks = verify_primal(design,J,p,alg)
    print("EXACT_PRIMAL_RANKS",d,ranks,flush=True)

    kernel = dict(exact_kernels(design,J+p,field))
    original=bracket["duals"][0]["dual"]
    scale=bracket["scale"]
    assert len(original["gram_factors"]) == len(design)
    variable_columns = []
    approximate_values = []
    for (label,n,rows), orig in zip(design,original["gram_factors"],strict=True):
        cols,positions = kernel.get(label,([],[]))
        for j,P in enumerate(cols):
            for k in range(j,len(cols)):
                Q = cols[k]
                ij = positions[j],positions[k]
                guess = F(sum(a*b for a,b in zip(orig[ij[0]],orig[ij[1]],strict=True)),scale**2)
                product_entries = [P[a]*Q[b] + (Q[a]*P[b] if j!=k else field.zero)
                                   for a,b in product(range(n),repeat=2)]
                variable_columns.append([dot(product_entries,[row[i] for row in rows],field)
                                         for i in range(len(rows[0]))])
                approximate_values.append(alg.constant(guess))
    unknown_nu = [t*c,-c,-t,field.one] + [field.zero]*len(p)
    targets = [alg.constant(d)*w,-w,w,-field.one]+[field.zero]*len(p)
    approx_nu = alg.constant(F(original["multipliers"][6]-original["multipliers"][7],scale))
    cols = [*variable_columns,unknown_nu]
    constraints = [list(row)+[b] for row,b in zip(zip(*cols,strict=True),targets,strict=True)]
    dual,dual_rank = solve_affine(constraints,[*approximate_values,approx_nu],field)
    print("DUAL_AFFINE_RANK",d,dual_rank,flush=True)
    iterator = iter(dual[:-1])
    exact_y = []
    for label,n,_ in design:
        cols,positions = kernel.get(label,([],[]))
        D = [[field.zero for _ in cols] for _ in cols]
        for j in range(len(cols)):
            for k in range(j,len(cols)):
                D[j][k] = D[k][j] = next(iterator)
        rank_psd(D,alg,(label,"dual compression"))
        exact_y.append([[fsum((cols[a][i]*D[a][b]*cols[b][j]
                               for a,b in product(range(len(cols)),repeat=2)),field)
                         for j in range(n)] for i in range(n)])
    return dict(d=d,w_polynomial=field_data["w_polynomial"],root_interval=[str(lo),str(hi)],
                ratio=encode(t),primal=[encode(a) for a in p],dual_nu=encode(dual[-1]),
                dual=[[[encode(a) for a in row] for row in A] for A in exact_y])


def verify_primal(design,J,p,alg):
    ranks = []
    for label,n,rows in design:
        entries = [dot(row,J+p,alg.field) for row in rows]
        ranks.append(rank_psd([entries[i*n:(i+1)*n] for i in range(n)],alg,label))
    return ranks


def verify(symbolic,record):
    d=record["d"]
    alg = OrderedAlgebraic(record["w_polynomial"],tuple(map(F,record["root_interval"])))
    field,w = alg.field,alg.root
    t,p,nu = alg.read(record["ratio"]),[alg.read(x) for x in record["primal"]],alg.read(record["dual_nu"])
    J,c = coordinates_from_ratio(d,t,alg)
    D = alg.constant(d)
    one = field.one
    zero = field.zero
    mu = -c*nu
    assert all(alg.sign(v)>0 for v in (J[0],J[1],J[2],J[3],one-t,t,c,w-one/D))
    assert J[0]*D-J[1]+J[2] == one and J[1] == t*J[0] and J[3] == t*J[2]
    design = load_design(symbolic,d,alg)
    dim,ker,_,basis,_ = symbolic
    full = [dot([alg.constant(a) for a in row],p,field) for row in basis.subs(dim,d).tolist()]
    assert all(not dot([alg.constant(a) for a in row],full,field) for row in ker.subs(dim,d).tolist())
    primal_ranks = verify_primal(design,J,p,alg)
    sums = [field.zero]*(4+len(p))
    dual_ranks = []
    for (label,n,rows),Y in zip(design,record["dual"],strict=True):
        A = [[alg.read(v) for v in r] for r in Y]
        dual_ranks.append(rank_psd(A,alg,(label,"dual")))
        for i,j in product(range(n),repeat=2):
            for k,q in enumerate(rows[i*n+j]):
                sums[k] += q*A[i][j]
    assert sums == [D*w+t*mu,-w-mu,w+t*nu,-one-nu]+[zero]*len(p)

    den = [-t*(D*nu-mu),D+(D+t)*nu-mu,-one-nu]
    rhs = [D*w+t*mu,-w-mu]
    margins = [w*den[0],w*den[1]-rhs[0],w*den[2]-rhs[1]]
    assert alg.sign(margins[2]) == 1
    assert margins == [margins[2]*t*t,-alg.constant(2)*margins[2]*t,margins[2]]
    assert alg.sign(den[0]) == 1 and alg.sign(fsum(den,field)) == 1
    if alg.sign(den[2]) > 0:
        vertex = -den[1]/(alg.constant(2)*den[2])
        if alg.sign(vertex) > 0 and alg.sign(one-vertex) > 0:
            assert alg.sign(den[0]+vertex*(den[1]+vertex*den[2])) == 1
    print("EXACT_OPTIMUM",d,"primal ranks",primal_ranks,"dual ranks",dual_ranks)
    print("EXACT_SEPTIC_FIELD_INTERVAL",d,*map(str,alg.interval))
    return True


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate",type=Path)
    parser.add_argument("--field",type=Path)
    parser.add_argument("--kernel",type=Path)
    parser.add_argument("--precise",type=Path)
    parser.add_argument("--bracket",type=Path)
    args=parser.parse_args()
    symbolic=model()
    def read(path):
        return json.loads(path.read_text(encoding="utf-8"))
    if args.field:
        record=synthesize(symbolic,*map(read,(args.field,args.kernel,args.precise,args.bracket)))
        assert verify(symbolic,record)
        args.certificate.write_text(json.dumps(record,indent=2)+"\n",encoding="utf-8")
    else:
        verify(symbolic,read(args.certificate))


