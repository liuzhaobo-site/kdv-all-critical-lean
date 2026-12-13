module
public import KdVFull.Literature.AdmissibleParameters
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
open Set Complex KdVFull.Static.CubicProfiles
open scoped ContDiff
namespace KdVFull.Literature.CC04

def wave (z : ℂ) : S := ⟨fun x => Complex.exp (z*(x:ℂ)),by
  change ContDiff ℝ ∞ (fun x : ℝ => Complex.exp (z*(x:ℂ)))
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp⟩
private theorem wave_deriv (z : ℂ) : D (wave z) = C z * wave z := by
  ext x
  simpa [D,wave,C,mul_comm] using (((hasDerivAt_id x).ofReal_comp.const_mul z).cexp).deriv
private theorem wave_airy (z : ℂ) : K (wave z) = C (z+z^3)*wave z := by
  rw [K,wave_deriv,Dscale,wave_deriv,Dscale,Dscale,wave_deriv]
  ext x
  change z*Complex.exp _ +z*(z*(z*Complex.exp _))=(z+z^3)*Complex.exp _
  ring
def rate (a b : ℝ) : ℂ := (b:ℂ)-I*(a:ℂ)
abbrev lastRate (a : ℝ) : ℂ := 2*I*(a:ℂ)
def rootWidth (a : ℝ) := Real.sqrt (3*a^2-1)
def coeff (L a : ℝ) :=
  let q := rootWidth a
  (Complex.exp (lastRate a*(L:ℂ))-Complex.exp (rate a q*(L:ℂ))) /
    (Complex.exp (rate a (-q)*(L:ℂ))-Complex.exp (rate a q*(L:ℂ)))

/-- Coron–Crépeau (2004), equations (2.81)–(2.82). -/
def printedWave (L a : ℝ) : S :=
  C (coeff L a)*wave (rate a (-rootWidth a)) +
  C (1-coeff L a)*wave (rate a (rootWidth a)) - wave (lastRate a)

private theorem width_pos {L a : ℝ} (ha : a ∈ admissibleParameters L) :
    0 < rootWidth a ∧ (rootWidth a)^2=3*a^2-1 := by
  have r := Real.sq_sqrt (show 0≤(3:ℝ) by norm_num)
  have h : 1 < |a| * Real.sqrt 3 := by
    have p : 1/Real.sqrt 3 < |a| := by
      by_contra! e
      exact ha.1 (abs_le.mp e)
    exact (div_lt_iff₀ (by positivity : (0:ℝ)<Real.sqrt 3)).mp p
  have h2 := (sq_lt_sq₀ zero_le_one (by positivity : 0≤ |a| * Real.sqrt 3)).mpr h
  rw [mul_pow,sq_abs,r,one_pow] at h2
  have u : 0<3*a^2-1 := by linarith only [h2]
  exact ⟨Real.sqrt_pos.mpr u,Real.sq_sqrt u.le⟩

private theorem rate_root {a b : ℝ} (h : b^2=3*a^2-1) :
    rate a b+(rate a b)^3 = -spectralParameter a := by
  apply Complex.ext
  · simp [rate,spectralParameter,pow_succ,Complex.mul_re,Complex.mul_im]
    linear_combination b*h
  · simp [rate,spectralParameter,pow_succ,Complex.mul_re,Complex.mul_im]
    linear_combination -3*a*h

private theorem last_root (a : ℝ) : lastRate a + (lastRate a)^3 = -spectralParameter a := by
  apply Complex.ext <;> simp [lastRate,spectralParameter,pow_succ,Complex.mul_re,Complex.mul_im]
  ring

private theorem wave_zero (z : ℂ) : eval 0 (wave z) = 1 := by
  change Complex.exp (z*((0:ℝ):ℂ))=1
  simp

theorem printedWave_spec {L a : ℝ} (hL : 0<L) (ha : a ∈ admissibleParameters L) :
    (∀ x, eval x (K (printedWave L a)) = -spectralParameter a * eval x (printedWave L a)) ∧
      eval 0 (printedWave L a)=0 ∧ eval L (printedWave L a)=0 ∧
      ∃ x ∈ Icc 0 L, eval x (printedWave L a) ≠ 0 := by
  let q := rootWidth a
  obtain ⟨qp,qs⟩ := width_pos ha
  have minus := rate_root (a := a) (b := -q) (by simpa [q] using qs)
  have plus := rate_root qs
  let r := rate a (-q)
  let s := rate a q
  let z := lastRate a
  let k := coeff L a
  have norms (b : ℝ) : ‖Complex.exp (rate a b*(L:ℂ))‖=Real.exp (b*L) := by
    simp [Complex.norm_exp,rate,Complex.mul_re,Complex.mul_im]
  have den : Complex.exp (r*(L:ℂ)) - Complex.exp (s*(L:ℂ)) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    have same := congrArg norm e
    change ‖Complex.exp (rate a (-q)*(L:ℂ))‖ = ‖Complex.exp (rate a q*(L:ℂ))‖ at same
    rw [norms,norms] at same
    replace same := Real.exp_injective same
    have qpos : 0<q := qp
    nlinarith only [same,mul_pos qpos hL]
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    simp only [printedWave,Ksub,Kadd,Kscale,wave_airy,map_sub,map_add,map_mul,eval_const,
      show rate a (-rootWidth a)+(rate a (-rootWidth a))^3 = _ from minus,plus,last_root]
    ring
  · simp only [printedWave,map_sub,map_add,map_mul,eval_const,wave_zero]; ring
  · change k*Complex.exp (r*(L:ℂ))+(1-k)*Complex.exp (s*(L:ℂ))-Complex.exp (z*(L:ℂ))=0
    have kv : k*(Complex.exp (r*(L:ℂ))-Complex.exp (s*(L:ℂ))) =
        Complex.exp (z*(L:ℂ))-Complex.exp (s*(L:ℂ)) := div_mul_cancel₀ _ den
    linear_combination kv
  · by_contra! h
    let y := printedWave L a
    have zy : EqOn y.val (C 0).val (Icc 0 L) := fun x hx => h x hx
    have d1 : EqOn (D y).val (D (C 0)).val (Icc 0 L) := fun _ hx => derivativeAgrees hL zy hx
    have h0 := left_mem_Icc.mpr hL.le
    have h1 := derivativeAgrees hL zy h0
    have h2 := derivativeAgrees hL d1 h0
    have I1 : k*r+(1-k)*s-z=0 := by
      simpa only [y,printedWave,D_sub,D_add,Dscale,wave_deriv,map_sub,map_add,map_mul,eval_const,
        wave_zero,D_const,map_zero,mul_one] using h1
    have I2 : k*(r*r)+(1-k)*(s*s)-z*z=0 := by
      simpa only [y,printedWave,D_sub,D_add,Dscale,wave_deriv,map_sub,map_add,map_mul,eval_const,
        wave_zero,D_const,show D 0=0 from D_const 0,map_zero,mul_one] using h2
    have nz (b : ℝ) (hb : b≠0) : rate a b≠z := by
      intro e
      apply hb
      simpa [z,lastRate,rate,Complex.mul_re,Complex.mul_im] using congrArg Complex.re e
    apply mul_ne_zero (sub_ne_zero.mpr (nz (-q) (neg_ne_zero.mpr qp.ne'))) (sub_ne_zero.mpr (nz q qp.ne'))
    change (r-z)*(s-z)=0
    linear_combination (r+s)*I1-I2

end KdVFull.Literature.CC04
