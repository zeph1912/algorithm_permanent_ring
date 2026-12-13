#!/usr/bin/env python3
"""Emit explicit rational witnesses; Lean checks every emitted inequality."""
from fractions import Fraction as Q
from math import log2, log, floor, ceil
from pathlib import Path

out = Path(__file__).resolve().parents[1] / 'Permanent' / 'RateCertificate.lean'
g=2**40
rs=[1]
while rs[-1]<654: rs.append((4*rs[-1]+2)//3)
def root(r):
    lo,hi=g+1,2*g-1
    while lo<hi:
        u=(lo+hi)//2
        if u*(u-g)**(r-1)>=g**r:hi=u
        else:lo=u+1
    return Q(lo,g)
cs=[Q(100,89)]+[root(r) for r in rs[1:]]
alphas=[Q(11,100)]
for r,c in zip(rs[1:],cs[1:]):
    lo,hi=0.,.5
    def e(x):return (log(float(c))-x*log(x)-(1-x)*log(1-x)-x*log(float(c-1)))/log(2)
    for _ in range(70):
        mid=(lo+hi)/2
        if e(mid)<.999992:lo=mid
        else:hi=mid
    alphas.append(Q(floor(lo*10**8),10**8))
ws=[2]+[rs[i]-rs[i-1] for i in range(1,len(rs))]
L=sum(w*a for w,a in zip(ws,alphas))
zs=[a*(c-1)/(1-a) for a,c in zip(alphas,cs)]
rc=root(655); ra=Q(1,2**24+1); rz=ra/((1-ra)*(rc-1))
delta=1-L+655*ra
print('r =',rs,'\nalpha =',alphas,'\nL =',L,'\nresidual =', (log(float(rc))+log(float(1+rz*(rc-1)))-float(delta)*log(float(rc-1))-float(ra)*log(float(rz)))/log(2))
def rat(x):
    x=Q(x)
    if x.denominator==1:return str(x.numerator) if x>=0 else f'({x.numerator})'
    return f'({x.numerator} / {x.denominator})'
def vec(xs):return '!['+', '.join(rat(x) for x in xs)+']'
s=['import Permanent.LogIntervals','import Permanent.ScheduleMass','','/-! A finite rational certificate for the advertised exponent. Explicit','parameters are sufficient for the existence theorem; search maximality,','construction time and stopping-rule properties are not asserted. -/','namespace Permanent','open Finset','noncomputable section','open scoped Classical','set_option maxRecDepth 8192','set_option maxHeartbeats 2000000','set_option exponentiation.threshold 1024','','def selectedCutoff : Fin 21 → ℕ := '+vec(rs),'def selectedWeight : Fin 21 → ℕ := '+vec(ws),'def selectedC : Fin 21 → ℝ := '+vec(cs),'def selectedAlpha : Fin 21 → ℝ := '+vec(alphas),'def selectedZ (i : Fin 21) : ℝ := selectedAlpha i * (selectedC i - 1) / (1 - selectedAlpha i)','def selectedL : ℝ := '+rat(L),'def selectedResidualC : ℝ := '+rat(rc),'def selectedResidualAlpha : ℝ := '+rat(ra),'def selectedResidualZ : ℝ := selectedResidualAlpha / ((1 - selectedResidualAlpha) * (selectedResidualC - 1))','def selectedGamma : ℝ := 999994 / 1000000','']

def loglemma(name,x):
    k=0;y=x
    while y<1:y*=2;k+=1
    assert 1<=y<=2
    z=(y-1)/(y+1)
    a=Q((z*10**9).__floor__(),10**9);b=a+Q(1,10**9)
    lo=Q(floor(log(float(x))*10**8)-1,10**8)
    hi=Q(ceil(log(float(x))*10**8)+1,10**8)
    s.extend([f'private theorem {name} : ({rat(lo)} : ℝ) ≤ Real.log {rat(x)} ∧',f'    Real.log {rat(x)} ≤ {rat(hi)} := by',f'  apply log_interval_of_scaled_bounds {rat(x)} {k} {rat(a)} {rat(b)}', '  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]',''])
    return lo,hi
for i,(c,a,z) in enumerate(zip(cs,alphas,zs)):
    loglemma(f'early_log_c_{i}',c);loglemma(f'early_log_b_{i}',1+z/(c-1));loglemma(f'early_log_z_{i}',z)
    s.extend([f'private theorem early_rate_{i} :',f'    Real.log (selectedC {i}) + Real.log (1 + selectedZ {i} / (selectedC {i} - 1)) -',f'      selectedAlpha {i} * Real.log (selectedZ {i}) ≤ selectedGamma * Real.log 2 := by',f'  have hc := early_log_c_{i}',f'  have hb := early_log_b_{i}',f'  have hz := early_log_z_{i}', '  have h2 := log_two_interval.1', '  norm_num [selectedC, selectedZ, selectedAlpha, selectedGamma] at *', '  linarith',''])
for name,x in [('res_log_c',rc),('res_log_b',1+rz*(rc-1)),('res_log_t',rc-1),('res_log_z',rz)]:loglemma(name,x)
s.extend(['theorem selected_residual_rate :','    Real.log selectedResidualC + Real.log (1 + selectedResidualZ * (selectedResidualC - 1)) -','      (1 - selectedL + 655 * selectedResidualAlpha) * Real.log (selectedResidualC - 1) -','      selectedResidualAlpha * Real.log selectedResidualZ ≤ selectedGamma * Real.log 2 := by','  have hc := res_log_c','  have hb := res_log_b','  have ht := res_log_t','  have hz := res_log_z','  have h2 := log_two_interval.1','  norm_num [selectedResidualC, selectedResidualAlpha, selectedResidualZ, selectedL, selectedGamma] at *','  linarith','','theorem selected_early_rate (i : Fin 21) :','    Real.log (selectedC i) + Real.log (1 + selectedZ i / (selectedC i - 1)) -','      selectedAlpha i * Real.log (selectedZ i) ≤ selectedGamma * Real.log 2 := by','  fin_cases i'])
for i in range(21):s.append(f'  · exact early_rate_{i}')
s.extend(['','theorem selected_early_basic (i : Fin 21) :','    1 ≤ selectedCutoff i ∧ 1 < selectedC i ∧ selectedC i < 2 ∧','      1 ≤ selectedC i * (selectedC i - 1) ^ (selectedCutoff i - 1) ∧','      0 < selectedZ i ∧ selectedZ i ≤ 1 ∧','      0 ≤ selectedAlpha i ∧ selectedAlpha i ≤ 1 := by','  fin_cases i <;> norm_num [selectedCutoff, selectedC, selectedAlpha, selectedZ]','','theorem selected_residual_basic :','    1 < selectedResidualC ∧ selectedResidualC < 2 ∧','      1 ≤ selectedResidualC * (selectedResidualC - 1) ^ 654 ∧','      0 < selectedResidualZ ∧ selectedResidualZ ≤ 1 ∧ 0 < selectedResidualAlpha := by','  norm_num [selectedResidualC, selectedResidualZ, selectedResidualAlpha]','','def selectedTime (j : ℕ) : ℕ := ∑ i : Fin 21, if i.val < j then selectedWeight i else 0','','theorem selectedTime_mono : Monotone selectedTime := by','  intro a b hab','  apply sum_le_sum','  intro i _','  dsimp only','  split_ifs <;> omega','','theorem selectedTime_zero : selectedTime 0 = 0 := by simp [selectedTime]','','theorem selectedTime_last : selectedTime 21 = 655 := by decide','','theorem selectedTime_step (i : Fin 21) :','    selectedCutoff i + 1 = selectedTime (i.val + 1) := by','  fin_cases i <;> decide','','theorem selected_schedule_weight (i : Fin 21) :','    scheduleWeights selectedTime 21 i = selectedWeight i := by','  fin_cases i <;> decide','','theorem selectedCutoff_strict : StrictMono selectedCutoff := by','  intro i j hij','  fin_cases i <;> fin_cases j <;> simp_all [selectedCutoff]','','theorem selectedCutoff_cap (i : Fin 21) : selectedCutoff i < 16777216 := by','  fin_cases i <;> decide','','theorem selected_mass : (∑ i : Fin 21, (selectedWeight i : ℝ) * selectedAlpha i) = selectedL := by','  norm_num [selectedWeight, selectedAlpha, selectedL, Fin.sum_univ_succ]','','end','end Permanent',''])
text='\n'.join(s)
roots=[]
for i,(r,c) in enumerate(zip(rs,cs)):
    roots.extend([f'private theorem early_root_{i} : 1 ≤ selectedC {i} * (selectedC {i} - 1) ^ (selectedCutoff {i} - 1) := by'])
    if i==0:roots.append('  norm_num [selectedC, selectedCutoff]')
    else:
        roots.extend([f'  change 1 ≤ ({rat(c)} : ℝ) * ({rat(c)} - 1) ^ ({r} - 1)',f'  exact rational_root_bound {c.numerator} {c.denominator} {r} (by decide) (by decide) (by decide) (by decide)'])
roots.extend(['', 'theorem selected_early_root (i : Fin 21) :', '    1 ≤ selectedC i * (selectedC i - 1) ^ (selectedCutoff i - 1) := by', '  fin_cases i'])
for i in range(21):roots.append(f'  · exact early_root_{i}')
roots.extend(['', 'theorem selected_residual_root : 1 ≤ selectedResidualC * (selectedResidualC - 1) ^ 654 := by', f'  exact rational_root_bound {rc.numerator} {rc.denominator} 655 (by decide) (by decide) (by decide) (by decide)', ''])
text=text.replace('theorem selected_early_basic', '\n'.join(roots)+'\ntheorem selected_early_basic')
text=text.replace('  fin_cases i <;> norm_num [selectedCutoff, selectedC, selectedAlpha, selectedZ]', '  refine ⟨?_, ?_, ?_, selected_early_root i, ?_, ?_, ?_, ?_⟩\n  all_goals fin_cases i <;> norm_num [selectedCutoff, selectedC, selectedAlpha, selectedZ]')
text=text.replace('  norm_num [selectedResidualC, selectedResidualZ, selectedResidualAlpha]', '  refine ⟨?_, ?_, selected_residual_root, ?_, ?_, ?_⟩ <;>\n    norm_num [selectedResidualC, selectedResidualZ, selectedResidualAlpha]')
text=text.replace('  dsimp only\n  split_ifs', '  split_ifs')
out.write_text(text)
