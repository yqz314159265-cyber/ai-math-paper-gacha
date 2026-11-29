"""Reproduce the finite checks with Python and SymPy; optionally save the rows."""
import argparse
from math import comb
from pathlib import Path
import json
import sympy as sp
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output', type=Path, help='Optional JSON destination')
args = parser.parse_args()

def coeff(n,k):
    return comb(n,k)**2 * comb(n+k,k)
def v2(m):
    return (m & -m).bit_length()-1 if m else None

checks=[]
for n in range(1,129):
    middle_even=all(coeff(n,k)%2==0 for k in range(1,n))
    top_v=v2(coeff(n,n))
    assert middle_even
    assert top_v == n.bit_count()
    checks.append({'n':n,'middle_coefficients_even':middle_even,'v2_top':top_v,'binary_popcount':n.bit_count()})

power_rows=[]
for r in range(0,11):
    n=1<<r
    cs=[coeff(n,k) for k in range(n+1)]
    assert all(c%2==0 for c in cs[1:n])
    assert v2(cs[n])==1
    power_rows.append({'r':r,'n':n,'degree':n,'top_coefficient':str(cs[n]),'v2_top':1})

x=sp.Symbol('x')
factor_search=[]
for n in range(1,31):
    expr=sum(coeff(n,k)*x**k for k in range(n+1))
    _, fs=sp.factor_list(expr)
    degrees=[int(sp.Poly(f,x).degree()) for f,e in fs for _ in range(e)]
    irreducible=(len(degrees)==1 and degrees[0]==n)
    factor_search.append({'n':n,'factor_degrees':degrees,'irreducible':irreducible})
    assert irreducible
if args.output:
    args.output.write_text(json.dumps({'all_n_1_to_128':checks,'power_two_certificate_inputs':power_rows,'sympy_exact_factor_search_1_to_30':factor_search},indent=2)+'\n',encoding='utf-8')
print('all middle coefficient parity and top valuation checks passed for n=1..128')
print('top valuation equals popcount(n); powers-of-two cases have valuation exactly one')
print('exact rational factorization found no counterexample for n=1..30')
print('first top valuations:',[(n,checks[n-1]['v2_top']) for n in range(1,17)])
