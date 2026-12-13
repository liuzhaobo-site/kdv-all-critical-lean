module
public import KdVFull.Endpoints.PositivePowers

@[expose] public section
noncomputable section
open Set KdV MeasureTheory
namespace KdVFull.Endpoints
variable {L : ℝ} (hL : 0 < L)

local notation "R" => complexPositiveResolvent hL

theorem resolvent_operator_identity {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    R s - R r = (r-s) • (R s * R r) :=
  ContinuousLinearMap.ext (fun x => complexPositive_difference hL hr hs x)

theorem positive_resolvents_commute {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Commute (R s) (R r) := by
  by_cases e : r=s
  · rw [e]
  have k : (r-s) • (R s * R r) = (r-s) • (R r * R s) := by
    apply ContinuousLinearMap.ext
    intro x
    have h := complexPositive_difference hL hr hs x
    have j := complexPositive_difference hL hs hr x
    change (r-s) • (R s (R r x)) = (r-s) • (R r (R s x))
    rw [←h,← neg_sub s r,neg_smul,←j,neg_sub]
  exact (smul_right_injective _ (sub_ne_zero.mpr e)) k

theorem positive_operator_continuous : ContinuousOn R (Ioi 0) := by
  intro r hr
  have hr' : 0 < r := hr
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let K := (2/r)*(‖R r‖+1)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨min (r/2) (ε/K), lt_min (by positivity) (div_pos hε hK),?_⟩
  intro s hs hd
  rw [Real.dist_eq] at hd
  have hs' : r/2 < s := by linarith [(abs_lt.mp (lt_min_iff.mp hd).1).1]
  have b : s⁻¹ ≤ 2/r := by
    rw [←one_div]; exact (div_le_div_iff₀ (show 0<s from hs) hr').mpr (by linarith)
  rw [dist_eq_norm,resolvent_operator_identity hL hr hs,norm_smul,Real.norm_eq_abs,abs_sub_comm]
  apply lt_of_le_of_lt _ ((lt_div_iff₀ hK).mp (lt_min_iff.mp hd).2)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (norm_mul_le ..).trans (mul_le_mul ((complexPositive_bound hL hs).trans b)
    (by linarith : ‖R r‖ ≤ ‖R r‖+1) (norm_nonneg _) (by positivity))

def regularizedKernel (α t : ℝ) : IntervalCL2 L →L[ℂ] IntervalCL2 L :=
  t^(α-1) • (R t * (1 - R 1))

theorem one_shift_on_graph {x f : IntervalCL2 L} (H : ComplexOperatorGraph L x f) :
    R 1 f = (1 - R 1) x := by
  have e := (complexPositive_graph hL zero_lt_one x f).mp H
  rw [one_smul,map_add] at e
  change _ = x - R 1 x
  exact eq_sub_iff_add_eq.mpr ((add_comm ..).trans e.symm)

theorem regularized_kernel_integrable {α : ℝ} (ha : α ∈ Ioo 0 1) :
    IntegrableOn (regularizedKernel hL α) (Ioi 0) := by
  have c : ContinuousOn (regularizedKernel hL α) (Ioi 0) :=
    (continuousOn_id.rpow_const (fun t ht => Or.inl (ne_of_gt ht))).smul
      ((positive_operator_continuous hL).mul continuousOn_const)
  have b : ‖R 1‖ ≤ 1 := by simpa using complexPositive_bound hL zero_lt_one
  have v : ‖(1 : IntervalCL2 L →L[ℂ] IntervalCL2 L)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  have j : ‖1 - R 1‖ ≤ 2 := (norm_sub_le ..).trans (by linarith only [b,v])
  have small {t : ℝ} (ht : 0 < t) : ‖R t * (1-R 1)‖ ≤ 2 := by
    have e : R t * (1 - R 1) = R 1 - t • (R t * R 1) := by
      apply ContinuousLinearMap.ext
      intro x
      change R t (x-R 1 x) = R 1 x - t • (R t (R 1 x))
      rw [map_sub]
      have k := complexPositive_difference hL zero_lt_one ht x
      rw [sub_smul,one_smul] at k
      calc
        _ = (R t x-R 1 x)+R 1 x-(R t (R 1 x)) := by abel
        _ = _ := by rw [k]; abel
    have rr := (norm_mul_le (R t) (R 1)).trans
      (mul_le_mul (complexPositive_bound hL ht) b (norm_nonneg _) (inv_nonneg.mpr ht.le))
    rw [mul_one] at rr
    have tb := mul_le_mul_of_nonneg_left rr ht.le
    rw [mul_inv_cancel₀ ht.ne'] at tb
    rw [e]
    apply (norm_sub_le ..).trans
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    linarith only [b,tb]
  have near : IntegrableOn (fun t : ℝ => t^(α-1)*2) (Ioo 0 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith [ha.1])).mul_const _
  have far : IntegrableOn (fun t : ℝ => t^(α-2)*2) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith [ha.2] : α-2 < -1) zero_lt_one).mul_const _
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  apply IntegrableOn.union
  · apply IntegrableOn.congr_set_ae (t := Ioo 0 1) _ Ioo_ae_eq_Ioc.symm
    apply near.mono' ((c.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo)
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro t ht
    rw [regularizedKernel,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact mul_le_mul_of_nonneg_left (small ht.1) (Real.rpow_nonneg ht.1.le _)
  · apply far.mono' ((c.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    have hp : 0 < t := zero_lt_one.trans ht
    rw [regularizedKernel,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
    calc
      _ ≤ t^(α-1)*(t⁻¹*2) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hp.le _)
        exact (norm_mul_le ..).trans (mul_le_mul (complexPositive_bound hL hp) j (norm_nonneg _) (inv_nonneg.mpr hp.le))
      _ = _ := by rw [show α-2=α-1-1 by ring,Real.rpow_sub_one hp.ne' (α-1)]; ring

def regularizedFraction (α : ℝ) : IntervalCL2 L →L[ℂ] IntervalCL2 L :=
  (Real.sin (Real.pi*α)/Real.pi) • ∫ t in Ioi 0, regularizedKernel hL α t

end KdVFull.Endpoints
