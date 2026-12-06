import sympy as s
from pathlib import Path
import json
x,z=s.symbols('x z'); R=s.Rational
b={1:s.Integer(1)}; p={1:s.Poly(1,x,domain=s.QQ)}
for j in range(1,9):
    b[j+1]=b[j]*R(2*j-1,2*j)
    if j<8:
        p[j+1],rem=s.div(s.Poly(x*x*p[j].as_expr()-b[j+1]*(x+1)**j,x,domain=s.QQ),s.Poly(x-1,x,domain=s.QQ))
        assert rem.is_zero
expected1=[(1,[1]),(2,[1,2]),(8,[3,9,8]),(16,[5,20,29,16]),(128,[35,175,345,325,128]),(256,[63,378,938,1218,843,256]),(1024,[231,1617,4830,7938,7651,4165,1024]),(2048,[429,3432,11979,23760,29115,22248,9949,2048])]
expected2=[R(-389,16384),R(-25671,5000000),R(8404853,644972544),R(1924779387611,64793042714624),R(100890627170063,2251799813685248),R(6310843160645696233,107946249863639334912),R(116097104130938445121,1638400000000000000000)]
print('SymPy',s.__version__)
for j in range(1,9):
    d,g=p[j].clear_denoms(); c=g.all_coeffs()[::-1]; v=p[j].eval(1)
    print(j,d,c,v,b[j+1],(d,c)==expected1[j-1]); assert v==2**j*b[j+1]
rows=[]; lines=['Complete rational coefficient lists (constant term to highest degree)','Entry k+1 in each list is the coefficient of z^k. All fractions are in lowest terms.','']
for r in range(4,11):
    m=r-2; P=p[m].as_expr()
    A=s.Poly(m+x*x+(x+m)**2,x,domain=s.QQ)
    N=s.Poly((x+1)**m*(x+m)**2*P.subs(x,x+m)-x*x*(x+m+1)**m*P,x,domain=s.QQ)
    Q=s.Poly(m*(2*x+m)*(x+m+1)**m*(x+1)**m,x,domain=s.QQ)
    q=Q.eval(1); assert q!=0
    e=r*(r-1)*(N.eval(1)/q)**2; diff=e-R(1,2)
    T=R(1,2) if r<6 else e
    D=T*Q**2-A*N**2
    F=s.Poly(D.as_expr().subs(x,1+z),z,domain=s.QQ)
    c=F.all_coeffs()[::-1]; d=F.degree(); lo=next(k for k,a in enumerate(c) if a); neg=[k for k,a in enumerate(c) if a<0]; zero=[k for k,a in enumerate(c) if a==0]
    assert s.Poly(F.as_expr().subs(z,x-1),x,domain=s.QQ)==D
    print(r,q,diff,diff-expected2[r-4],d,lo,neg,zero,'first',c[lo],'last',c[-1])
    rows.append({'r':r,'degree':int(d),'lowest_nonzero_power':lo,'coefficients':[str(a) for a in c]})
    lines.extend([f'r = {r}; degree = {d}; count = {len(c)}', '['+',\n '.join(map(str,c))+']',''])
Path(__file__).with_name('exact_coefficients.txt').write_text('\n'.join(lines),encoding='utf-8')
Path(__file__).with_name('exact_coefficients.json').write_text(json.dumps(rows,ensure_ascii=False,indent=2),encoding='utf-8')
