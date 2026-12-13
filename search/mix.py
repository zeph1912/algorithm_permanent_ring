import math,numpy as np,sys
from scipy.optimize import linprog,minimize
def perf(w,d,B):
 a=np.logaddexp2(0,-w)
 C=a+np.logaddexp2(0,w-d)
 return C+np.minimum(d,np.maximum(0,(B-1)*w-a))/B

def solve(N=80):
 b=np.arange(1,N+1)
 w=np.geomspace(.0005,8.,160)
 d=np.r_[np.arange(.1,15,.2),np.inf]
 W,D=np.meshgrid(w,d)
 W,D=W.flatten(),D.flatten()
 def lp():
  A=perf(W[None,:],D[None,:],b[:,None])
  tail=np.where(np.isinf(D),W,0)+np.logaddexp2(0,-W)+np.logaddexp2(0,W-D)
  A=np.vstack((A,tail))
  c=np.r_[np.zeros(len(W)),1.]
  res=linprog(c,A_ub=np.c_[A,-np.ones(len(A))],b_ub=np.zeros(len(A)),A_eq=np.r_[np.ones(len(W)),0.][None,:],b_eq=[1.],method='highs',options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
  assert res.success
  p=res.x[:-1]
  vals=[(W[i],D[i],p[i]) for i in range(len(W)) if p[i]>1e-10]
  return res.fun,vals,-res.ineqlin.marginals
 for t in range(7):
  g,vals,q=lp()
  print(t,g,'weights',[(round(float(w),9),round(float(d),9),round(float(p),9)) for w,d,p in vals],'adversary',[(i+1,round(float(v),7)) for i,v in enumerate(q) if v>1e-7],flush=True)
  W=[];D=[]
  for w,d,p in vals:
   for u in [w*math.exp(.03*0.27**t*i) for i in range(-4,5)]:
    for v in ([d+.09*0.27**t*i for i in range(-5,6)] if np.isfinite(d) else [d]):
     W.append(u);D.append(v)
  W=np.array(W);D=np.array(D)
if __name__=='__main__':solve(int(sys.argv[1]) if len(sys.argv)>1 else 80)
