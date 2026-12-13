module
public import KdVFull.Literature.AppendixCoefficient

@[expose] public section
noncomputable section
open Complex Set
namespace KdVFull.Literature.CC04

/-- The six coefficients in (C.4)–(C.5). X, Y, Z are the exponentials
with spatial rates −q−ia, q−ia and 2ia, respectively. -/
def printedParticular (a q : ℝ) (k X Y Z : ℂ) :=
  let t : ℂ := a
  let u : ℂ := q
  show ℂ from -(k^2*I*rate a (-q))/(2*(24*t^3-9*t+3*I*u))*X^2 -
    ((1-k)^2*I*rate a q)/(2*(24*t^3-9*t-3*I*u))*Y^2 +
    k*(1-k)/(12*t^2-3)*X*Y + 1/(24*t^2)*Z^2 -
    k*I*(-u+I*t)/(2*(12*t^3-3*t))*X*Z -
    I*(1-k)*(u+I*t)/(2*(12*t^3-3*t))*Y*Z

theorem printed_particular_square {a q : ℝ} (hq : 0<q) (qa : q^2=3*a^2-1)
    (na : a≠0) (k X Y Z : ℂ) :
    printedParticular a q k X Y Z =
      -(k*X/rate a (-q)+(1-k)*Y/rate a q-Z/lastRate a)^2/6 := by
  let t : ℂ := a
  let u : ℂ := q
  let r := rate a (-q)
  let s := rate a q
  let z : ℂ := lastRate a
  have g : u^2=3*t^2-1 := by dsimp [u,t]; exact_mod_cast qa
  have i := Complex.I_sq
  have rn : r≠0 := fun h => hq.ne' (by simpa [r,rate,Complex.mul_re] using congrArg Complex.re h)
  have sn : s≠0 := fun h => hq.ne' (by simpa [s,rate,Complex.mul_re] using congrArg Complex.re h)
  have zn : z≠0 := by simp [z,lastRate,na]
  have rt : r = -u-I*t := by simp [r,u,t,rate]
  have st : s = u-I*t := rfl
  have zt : z = 2*I*t := rfl
  have dr : 24*t^3-9*t+3*I*u = 3*I*r^3 := by
    rw [rt]
    linear_combination (3*I*u-9*t)*g + (9*u^2*t+9*I*u*t^2+3*t^3*I^2-3*t^3)*i
  have ds : 24*t^3-9*t-3*I*u = 3*I*s^3 := by
    rw [st]
    linear_combination (-3*I*u-9*t)*g + (9*u^2*t-9*I*u*t^2+3*t^3*I^2-3*t^3)*i
  have rs : 12*t^2-3 = -(3*r*s) := by
    rw [rt,st]
    linear_combination -3*g + 3*t^2*i
  have zz : 24*t^2 = -(6*z^2) := by rw [zt]; linear_combination 24*t^2*i
  have rr : r*(-u+I*t)=4*t^2-1 := by rw [rt]; linear_combination g-t^2*i
  have ss : s*(u+I*t)=4*t^2-1 := by rw [st]; linear_combination g-t^2*i
  have mix : (2:ℂ)*(12*t^3-3*t) = 6*t*(4*t^2-1) := by ring
  have tn : t≠0 := Complex.ofReal_ne_zero.mpr na
  have nn : 4*t^2-1≠0 := by
    intro e
    dsimp [t] at e
    have v : 4*a^2-1=0 := by exact_mod_cast e
    nlinarith only [qa,v,sq_nonneg q]
  unfold printedParticular
  change -(k^2*I*r)/(2*(24*t^3-9*t+3*I*u))*X^2-
    (1-k)^2*I*s/(2*(24*t^3-9*t-3*I*u))*Y^2+
    k*(1-k)/(12*t^2-3)*X*Y+1/(24*t^2)*Z^2-
    k*I*(-u+I*t)/(2*(12*t^3-3*t))*X*Z-
    I*(1-k)*(u+I*t)/(2*(12*t^3-3*t))*Y*Z= -(k*X/r+(1-k)*Y/s-Z/z)^2/6
  rw [dr,ds,rs,zz,mix]
  have cr : (-u+I*t)/(4*t^2-1) = 1/r := by
    apply (div_eq_div_iff nn rn).mpr
    linear_combination rr
  have cs : (u+I*t)/(4*t^2-1) = 1/s := by
    apply (div_eq_div_iff nn sn).mpr
    linear_combination ss
  have iz : I*z= -2*t := by rw [zt]; linear_combination 2*t*i
  have C (a₀ B w : ℂ) (w₀ : w≠0) (H : B/(4*t^2-1) = 1/w) :
      -(a₀*I*B)/(6*t*(4*t^2-1)) = a₀/(3*w*z) := by
    have hw : B*w=4*t^2-1 := by simpa only [one_mul] using (div_eq_div_iff nn w₀).mp H
    apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) tn) nn)
      (mul_ne_zero (mul_ne_zero (by norm_num) w₀) zn)).mpr
    linear_combination -3*a₀*(B*w)*iz + 6*a₀*t*hw
  have c₁ := C k _ r rn cr
  have c₂ := C (1-k) _ s sn cs
  rw [mul_comm I (1-k)]
  linear_combination (norm := (field_simp [rn,sn,zn,tn,nn,Complex.I_ne_zero]; ring)) c₁*X*Z+c₂*Y*Z

theorem printed_k1_zero_ne {L a : ℝ} (hL : 0<L) (ha : a ∈ admissibleParameters L) :
    printedParticular a (rootWidth a) (coeff L a) 1 1 1 ≠ 0 := by
  obtain ⟨p,q,n⟩ := appendix_width ha
  rw [printed_particular_square p q n]
  simp only [mul_one]
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (antiderivative_at_zero_ne hL ha))) (by norm_num)

end KdVFull.Literature.CC04
