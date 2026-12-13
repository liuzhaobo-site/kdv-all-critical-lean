module
public import KdVFull.Literature.ExplicitWave
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section
noncomputable section
open Complex Set
namespace KdVFull.Literature.CC04

theorem appendix_width {L a : ℝ} (ha : a ∈ admissibleParameters L) :
    0 < rootWidth a ∧ (rootWidth a)^2 = 3*a^2-1 ∧ a≠0 := by
  have h : (1/Real.sqrt 3) < |a| := by
    by_contra! e
    exact ha.1 (abs_le.mp e)
  have h' := (div_lt_iff₀ (by positivity : 0<Real.sqrt 3)).mp h
  have p := (sq_lt_sq₀ zero_le_one (by positivity : 0≤|a| * Real.sqrt 3)).mpr h'
  rw [mul_pow,sq_abs,Real.sq_sqrt (by norm_num),one_pow] at p
  have q : 0<3*a^2-1 := by linarith only [p]
  exact ⟨Real.sqrt_pos.mpr q,Real.sq_sqrt q.le,fun e => by rw [e] at q; norm_num at q⟩

/-- The real part of the normalized coefficient (2.82) exceeds one half. -/
theorem half_lt_coeff_re {L a : ℝ} (hL : 0<L) (hq : 0<rootWidth a) :
    (1:ℝ)/2 < (coeff L a).re := by
  let q := rootWidth a
  let E := Complex.exp (-(I*(a:ℂ))*(L:ℂ))
  let U := Complex.exp (3*I*(a:ℂ)*(L:ℂ))
  have f (c : ℝ) : Complex.exp (rate a c*(L:ℂ)) = (Real.exp (c*L):ℂ)*E := by
    rw [Complex.ofReal_exp,←Complex.exp_add]
    congr 1
    push_cast
    dsimp [rate,E]
    ring
  have g : Complex.exp (lastRate a*(L:ℂ)) = U*E := by
    rw [show U*E = Complex.exp (3*I*(a:ℂ)*(L:ℂ)+ -(I*(a:ℂ))*(L:ℂ)) from
      (Complex.exp_add ..).symm]
    congr 1
    dsimp [lastRate]
    ring
  have qL := mul_pos hq hL
  have d : Real.exp (-(q*L)) < Real.exp (q*L) := Real.exp_lt_exp.mpr (by dsimp [q]; linarith)
  have d₁ : (2:ℝ) < Real.exp (q*L)+Real.exp (-(q*L)) := by
    have h := Real.one_lt_cosh.mpr qL.ne'
    rw [Real.cosh_eq] at h
    linarith
  have u : U.re ≤ 1 := by
    apply (Complex.re_le_norm U).trans
    simp [U,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have k : coeff L a = (U-(Real.exp (q*L):ℂ))/((Real.exp (-(q*L))-Real.exp (q*L):ℝ):ℂ) := by
    rw [coeff,g,f,f,neg_mul,←sub_mul,←sub_mul]
    push_cast
    exact mul_div_mul_right _ _ (Complex.exp_ne_zero _)
  rw [k,Complex.div_ofReal_re,Complex.sub_re,Complex.ofReal_re,
      lt_div_iff_of_neg (sub_neg.mpr d)]
  linarith only [u,d₁]

/-- Nonzero value at zero of the exponential antiderivative of (2.81). -/
theorem antiderivative_at_zero_ne {L a : ℝ} (hL : 0<L) (ha : a ∈ admissibleParameters L) :
    coeff L a / rate a (-rootWidth a) + (1-coeff L a)/rate a (rootWidth a)
      - 1/lastRate a ≠ 0 := by
  obtain ⟨qp,_,an⟩ := appendix_width ha
  let q := rootWidth a
  let k := coeff L a
  have nz (c : ℝ) (hc : c≠0) : rate a c ≠ 0 := fun e =>
    hc (by simpa [rate,Complex.mul_re,Complex.mul_im] using congrArg Complex.re e)
  have zn : lastRate a≠0 := by simp [lastRate,an]
  intro e
  change k/rate a (-q)+(1-k)/rate a q-1/lastRate a=0 at e
  have H : k*(rate a q-rate a (-q))*lastRate a=rate a (-q)*(rate a q-lastRate a) := by
    let r := rate a (-q)
    let s := rate a q
    let z : ℂ := lastRate a
    have rn : r≠0 := nz _ (neg_ne_zero.mpr qp.ne')
    have sn : s≠0 := nz _ qp.ne'
    have nz' : z≠0 := zn
    change k/r+(1-k)/s-1/z=0 at e
    change k*(s-r)*z=r*(s-z)
    field_simp [rn,sn,nz',Complex.ofReal_ne_zero.mpr an] at e
    linear_combination e
  have J := congrArg Complex.im H
  simp [rate,lastRate,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im] at J
  have h : 2*(q*a)*(2*k.re-1)=0 := by linear_combination J
  have x := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) (mul_ne_zero qp.ne' an))
  linarith only [x,half_lt_coeff_re hL qp]

end KdVFull.Literature.CC04
