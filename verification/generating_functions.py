"""Symbolic strip series and independent board-row enumeration for widths 5,6."""
from collections import defaultdict
import itertools
import sympy as sp
from classify import valids


x=sp.symbols("x")


def determinant(matrix):
    size=len(matrix)
    terms=[]
    for perm in itertools.permutations(range(size)):
        inversions=sum(perm[i]>perm[j] for i in range(size) for j in range(i+1,size))
        term=(-1)**inversions
        for i,j in enumerate(perm):
            term*=matrix[i][j]
        terms.append(term)
    return sp.expand(sum(terms))


def formula(w):
    m=w-2
    matrix=[[(1-x if i==j else 0)-x**(4-max(0,j-i)) for j in range(m)] for i in range(m)]
    d=determinant(matrix)
    augmented=[[a+1 for a in row] for row in matrix]
    s=determinant(augmented)-d
    result=sp.cancel((d+x**3*s)/((1-x)*d)-1)
    a,b=sp.fraction(result)
    if b.subs(x,0)==-1:
        a,b=-a,-b
    assert b.subs(x,0)==1
    return sp.expand(a),sp.expand(b)


def literal_rows(width, height_limit):
    """Append one row at a time and check the previous row's literal degrees."""
    m=1<<width
    degree_ok=valids(width)
    counts={(0,0):1}
    answer=[1]
    cache={}
    for _ in range(height_limit):
        next_counts=defaultdict(int)
        for (a,b),v in counts.items():
            if (a,b) not in cache:
                cache[a,b]=[c for c in range(m) if degree_ok(a,b,c)]
            for c in cache[a,b]:
                next_counts[b,c]+=v
        counts=next_counts
        answer.append(sum(v for (a,b),v in counts.items() if degree_ok(a,b,0)))
    return answer


def main():
    expected={
        5:(x*(1+3*x**2+3*x**3+x**4+4*x**5+3*x**6+x**8+x**9),
           (1+x)*(1-x+x**2)*(1-x-x**3-2*x**4-x**7)),
        6:(x*(1+4*x**2+5*x**3+4*x**4+9*x**5+6*x**6+2*x**7+6*x**8+4*x**9+x**11+x**12),
           1-x-4*x**4-x**5-3*x**6-6*x**7-2*x**9-4*x**10-x**13)}
    for w,(en,ed) in expected.items():
        n,d=formula(w)
        assert sp.expand(n-en)==0 and sp.expand(d-ed)==0
        assert sp.expand(x*n+(1+x)*d)==1
        direct=literal_rows(w,40)
        positive=[0]+direct[1:]
        for i in range(41):
            assert sum(d.coeff(x,k)*positive[i-k] for k in range(i+1))==n.coeff(x,i)
        print("width",w,"numerator",n,"denominator",d,"local counts n=1..15",direct[1:16])


if __name__=="__main__":
    main()
