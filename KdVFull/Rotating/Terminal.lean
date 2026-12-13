module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Set MeasureTheory
namespace KdVFull.Rotating

theorem density_small_sup {f δ : ℝ} (hδ : δ ≤ 1) (hf : 1/2 ≤ f) (hd : |f-1| ≤ δ) :
    |1/f^2-1| ≤ 6*δ ∧ |(f-1/f)^2/2| ≤ 5*δ := by
  have hpos : 0 < f := by linarith
  have hi : 0 ≤ 1/f := by positivity
  have hi' : 1/f ≤ 2 := (div_le_iff₀ hpos).mpr (by linarith)
  have hr : |1/f+(1/f)^2| ≤ 6 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hi') (show 0 ≤ 2+1/f by linarith)]
  have h₁ : |1/f^2-1| ≤ 6*δ := by
    rw [show 1/f^2-1 = -(f-1)*(1/f+(1/f)^2) by field_simp; ring,abs_mul,abs_neg]
    calc
      _ ≤ δ*6 := mul_le_mul hd hr (abs_nonneg _) ((abs_nonneg _).trans hd)
      _ = _ := by ring
  refine ⟨h₁, ?_⟩
  have hv : |f-1/f| ≤ 3*δ := by
    rw [show f-1/f = (f-1)*(1+1/f) by field_simp; ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+1/f)]
    nlinarith [mul_le_mul_of_nonneg_left (show 1+1/f ≤ 3 by linarith) (abs_nonneg (f-1))]
  have hδ₀ := (abs_nonneg (f-1)).trans hd
  rw [abs_of_nonneg (by positivity)]
  have hs := mul_self_le_mul_self (abs_nonneg _) hv
  rw [← sq_abs] at *
  nlinarith [mul_nonneg hδ₀ (sub_nonneg.mpr hδ)]

noncomputable def terminalMoment (L κ : ℝ) (H Hx w f : ℝ → ℝ) :=
  let h := fun x => 1/(f x)^2-1
  let b := fun x => (f x-1/f x)^2/2
  let P := fun x => ∫ z in L..x, h z
  ∫ x in 0..L, H x*(h x-b x)+(κ-Hx x*P x)*b x+κ*w x*(P x)^2

/-- A uniform bound on f(T)−1 controls the actual terminal moment with an explicit
constant independent of the terminal time and of the shape of the control. -/
theorem terminal_upper {L κ M δ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    {H Hx w f : ℝ → ℝ} (hk : |κ| ≤ M)
    (hfields : ∀ x ∈ Icc 0 L, |H x| ≤ M ∧ |Hx x| ≤ M ∧ |w x| ≤ 1 ∧
      1/2 ≤ f x ∧ |f x-1| ≤ δ) :
    |terminalMoment L κ H Hx w f| ≤ (11*M + 5*(M+M*(6*L)) + M*(6*L)^2)*δ*L := by
  let h := fun x => 1/(f x)^2-1
  let b := fun x => (f x-1/f x)^2/2
  let P := fun x => ∫ z in L..x, h z
  have hm := (abs_nonneg κ).trans hk
  have hbds (x) (hx : x ∈ Icc 0 L) : |h x| ≤ 6*δ ∧ |b x| ≤ 5*δ :=
    density_small_sup hδ' (hfields x hx).2.2.2.1 (hfields x hx).2.2.2.2
  have hp (x) (hx : x ∈ Icc 0 L) : |P x| ≤ (6*L)*δ := by
    have hz : ∀ z ∈ uIoc L x, ‖h z‖ ≤ 6*δ := by
      intro z hz
      have hseg : z ∈ Icc x L := by simpa [uIcc_of_ge hx.2] using (uIoc_subset_uIcc hz)
      exact (hbds z ⟨hx.1.trans hseg.1,hseg.2⟩).1
    have hval := intervalIntegral.norm_integral_le_of_norm_le_const hz
    rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hx.2)] at hval
    exact hval.trans (by nlinarith [mul_nonneg hδ hx.1])
  have hleaf (x) (hx : x ∈ uIoc 0 L) :
      ‖H x*(h x-b x)+(κ-Hx x*P x)*b x+κ*w x*(P x)^2‖ ≤
        (11*M + 5*(M+M*(6*L)) + M*(6*L)^2)*δ := by
    have hI : x ∈ Icc 0 L := by simpa [uIcc_of_le hL] using (uIoc_subset_uIcc hx)
    obtain ⟨hs, ht, hw, _, _⟩ := hfields x hI
    obtain ⟨hh,hb⟩ := hbds x hI
    have hpδ := hp x hI
    have hp₁ : |P x| ≤ 6*L := hpδ.trans (by nlinarith [mul_nonneg hL (sub_nonneg.mpr hδ')])
    have hdiff : |h x-b x| ≤ 11*δ := (abs_sub _ _).trans (by linarith)
    have hcoeff : |κ-Hx x*P x| ≤ M+M*(6*L) := by
      apply (abs_sub _ _).trans
      rw [abs_mul]
      exact add_le_add hk (mul_le_mul ht hp₁ (abs_nonneg _) hm)
    have hP2 : |P x|^2 ≤ (6*L)^2*δ := by
      have hprod := mul_le_mul hp₁ hpδ (abs_nonneg _) (by positivity)
      nlinarith
    rw [Real.norm_eq_abs]
    refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) (le_refl _)).trans ?_)
    simp only [abs_mul,abs_pow]
    calc
      _ ≤ M*(11*δ)+(M+M*(6*L))*(5*δ)+(M*1)*((6*L)^2*δ) := by gcongr
      _ = _ := by ring
  have htotal := intervalIntegral.norm_integral_le_of_norm_le_const hleaf
  simpa [terminalMoment,h,b,P,abs_of_nonneg hL] using htotal

end KdVFull.Rotating
