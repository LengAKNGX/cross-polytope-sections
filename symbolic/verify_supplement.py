import sympy as s
import json
from pathlib import Path
x,z=s.symbols('x z'); QQ=s.QQ
p={1:s.Poly(1,x,domain=QQ)}; b=s.Integer(1)
for j in range(1,8):
    b*=s.Rational(2*j-1,2*j)
    F=s.Poly(x**2*p[j].as_expr()-b*(x+1)**j,x,domain=QQ)
    p[j+1],rem=F.div(s.Poly(x-1,x,domain=QQ))
    assert rem.is_zero
    print('recursion',j,'remainder',rem.as_expr())
expected={6:(18,10077696,3366005),7:(22,64793042714624,141858374140300),8:(26,140737488355328,749685970130823),9:(30,107946249863639334912,1071632564382858730084),10:(34,6400000000000000000,103297104130938445121)}
results={}; lines=[]
for r in range(6,11):
    m=r-2; P=p[m].as_expr()
    A=s.Poly(m+x*x+(x+m)**2,x,domain=QQ)
    N=s.Poly((x+1)**m*(x+m)**2*P.subs(x,x+m)-x*x*(x+m+1)**m*P,x,domain=QQ)
    Q=s.Poly(m*(2*x+m)*(x+m+1)**m*(x+1)**m,x,domain=QQ)
    assert Q.eval(1)!=0
    e=r*(r-1)*(N.eval(1)/Q.eval(1))**2
    D=e*Q**2-A*N**2
    C=s.Poly((1+z)**2*D.as_expr().subs(x,1+z)-z*z*Q.as_expr().subs(x,1+z)**2/128,z,domain=QQ)
    assert C.nth(0)==C.nth(1)==0
    R,rem=C.div(s.Poly(z*z,z,domain=QQ)); assert rem.is_zero
    d=R.degree(); a=[R.nth(k) for k in range(d+1)]
    L=s.ilcm(*[v.q for v in a]); ints=[int(L*v) for v in a]; mn=min(ints); ks=[k for k,v in enumerate(ints) if v==mn]
    actual=(d,int(L),mn); print(r,'Q1',Q.eval(1),'C0,C1',C.nth(0),C.nth(1),'actual',actual,'match',actual==expected[r],'min powers',ks,'positive',sum(1 for v in a if v>0),'min rational',s.Rational(mn,L))
    results[str(r)]={'degree':d,'L':str(L),'minimum_integer_coefficient':str(mn),'minimum_powers':ks,'coefficients':[str(v) for v in a],'integer_coefficients':[str(v) for v in ints]}
    lines.append(f'r = {r}; degree = {d}; L = {L}; min(L*R) = {mn}; min powers = {ks}\nR coefficients (ascending):\n['+',\n '.join(map(str,a))+']\n\nL*R integer coefficients (ascending):\n['+',\n '.join(map(str,ints))+']\n')
out=Path(__file__).resolve().parent
(out/'supplement_coefficients.txt').write_text('\n'.join(lines),encoding='utf-8')
(out/'supplement_coefficients.json').write_text(json.dumps(results,indent=2),encoding='utf-8')
print('SymPy',s.__version__)
