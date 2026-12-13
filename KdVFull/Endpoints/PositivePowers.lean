module
public import KdVFull.Endpoints.PositiveComplex
public import KdVFull.Endpoints.AllLengthCore
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section
open Set KdV MeasureTheory
namespace KdVFull.Endpoints

/-- Positive fractional power on D(A) with arbitrary kernel. The
integrand is the positive-shift resolvent applied to f=Ax. -/
def axisIntegrand {L : ℝ} (hL : 0 < L) (α : ℝ) (f : IntervalCL2 L) (t : ℝ) :=
  t^(α-1) • complexPositiveResolvent hL t f

theorem positive_fraction_integrable {L α : ℝ} (hL : 0 < L) (hα : α ∈ Ioo 0 1)
    {x f : IntervalCL2 L} (h : ComplexOperatorGraph L x f) :
    IntegrableOn (axisIntegrand hL α f) (Ioi 0) := by
  have hc : ContinuousOn (axisIntegrand hL α f) (Ioi 0) :=
    (continuousOn_id.rpow_const (fun _ ht => Or.inl (ne_of_gt ht))).smul
      (complexPositive_continuous hL f)
  have estimate {t : ℝ} (ht : 0 < t) (v : IntervalCL2 L) :
      ‖complexPositiveResolvent hL t v‖ ≤ t⁻¹*‖v‖ :=
    ((complexPositiveResolvent hL t).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (complexPositive_bound hL ht) (norm_nonneg _))
  have small {t : ℝ} (ht : 0 < t) : ‖complexPositiveResolvent hL t f‖ ≤ 2*‖x‖ := by
    let R := (complexPositiveResolvent hL t).restrictScalars ℝ
    have he := (complexPositive_graph hL ht x f).mp h
    change x = R (t • x+f) at he
    rw [map_add,map_smul] at he
    have bv := mul_le_mul_of_nonneg_left (estimate ht x) ht.le
    have eq : t*(t⁻¹*‖x‖)=‖x‖ := by rw [←mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]
    rw [eq] at bv
    change t*‖R x‖ ≤ ‖x‖ at bv
    change ‖R f‖ ≤ _
    calc
      _ = ‖x-t • R x‖ := by
        apply congrArg norm
        calc
          R f = (t • R x + R f) - t • R x := by abel
          _ = x - t • R x := congrArg (fun w => w-t • R x) he.symm
      _ ≤ ‖x‖ + ‖t • R x‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_smul,Real.norm_of_nonneg ht.le]; linarith only [bv]
  have near : IntegrableOn (fun t : ℝ => t^(α-1)*(2*‖x‖)) (Ioo 0 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith [hα.1])).mul_const _
  have far : IntegrableOn (fun t : ℝ => t^(α-2)*‖f‖) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith [hα.2] : α-2 < -1) zero_lt_one).mul_const _
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  apply IntegrableOn.union
  · apply IntegrableOn.congr_set_ae (t := Ioo 0 1) _ Ioo_ae_eq_Ioc.symm
    apply near.mono' ((hc.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo)
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro t ht
    rw [axisIntegrand,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact mul_le_mul_of_nonneg_left (small ht.1) (Real.rpow_nonneg ht.1.le _)
  · apply far.mono' ((hc.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := zero_lt_one.trans ht
    rw [axisIntegrand,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg ht'.le _)]
    calc
      _ ≤ t^(α-1)*(t⁻¹*‖f‖) := mul_le_mul_of_nonneg_left (estimate ht' f) (Real.rpow_nonneg ht'.le _)
      _ = _ := by rw [show α-2=α-1-1 by ring,Real.rpow_sub_one ht'.ne' (α-1)]; ring

def positiveFraction {L : ℝ} (hL : 0 < L) (α : ℝ) (f : IntervalCL2 L) :=
  (Real.sin (Real.pi*α)/Real.pi) • ∫ t in Ioi 0, axisIntegrand hL α f t

def positivePowerCore {L : ℝ} (hL : 0 < L) (s : ℝ) : Set (IntervalCL2 L × IntervalCL2 L) :=
  if s = (⌊s⌋₊:ℝ) then {p | KdVComplexIterate L ⌊s⌋₊ p.1 p.2}
  else {p | ∃ u f, KdVComplexIterate L ⌊s⌋₊ p.1 u ∧ ComplexOperatorGraph L u f ∧
    IntegrableOn (axisIntegrand hL (s-⌊s⌋₊) f) (Ioi 0) ∧ p.2=positiveFraction hL (s-⌊s⌋₊) f}

/-- Test directions lie in the positive-power graph closure on the full
complex space at every length, including lengths with a static kernel. -/
theorem test_mem_positive_power {L s : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (ψ : SmoothInput L) :
    ∃ z : IntervalCL2 L, (embedReal L (testState ψ),z) ∈ closure (positivePowerCore hL s) := by
  let m := ⌊s⌋₊
  let v := testKdV^[m] ψ
  have hg := compact_complex_iterate hL m ψ
  by_cases eq : s = (⌊s⌋₊:ℝ)
  · refine ⟨embedReal L (testState v),subset_closure ?_⟩
    rw [positivePowerCore,ite_eq_left eq]
    exact hg
  · let α := s-(m:ℝ)
    have ha : α ∈ Ioo 0 1 := ⟨sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le hs) (Ne.symm eq)),
      by dsimp [α,m]; linarith [Nat.lt_floor_add_one s]⟩
    have H := compact_complex_iterate hL 1 v
    obtain ⟨f,hf,_⟩ := H
    refine ⟨positiveFraction hL α f,subset_closure ?_⟩
    rw [positivePowerCore,ite_eq_right eq]
    exact ⟨_,f,hg,hf,positive_fraction_integrable hL ha hf,rfl⟩
end KdVFull.Endpoints
