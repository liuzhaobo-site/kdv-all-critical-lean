module
public import KdVFull.Endpoints.IntegerDomains
public import KdVFull.Linear.Generator

@[expose] public section
noncomputable section
open Set KdV Filter MeasureTheory
open scoped Topology
namespace KdVFull.Endpoints
variable {L : ℝ} (hL : 0<L)
local notation "R" => complexPositiveResolvent hL
local notation "S" => (1 - R 1)

def scaledShift (n : ℕ) : IntervalCL2 L →L[ℂ] IntervalCL2 L := ((n:ℝ)+1) • R ((n:ℝ)+1)

private theorem scaledShift_bound (n : ℕ) (x : IntervalCL2 L) : ‖scaledShift hL n x‖ ≤ ‖x‖ := by
  let t : ℝ := n+1
  have p : 0<t := by dsimp [t]; positivity
  change ‖t • R t x‖ ≤ ‖x‖
  rw [norm_smul,Real.norm_of_nonneg p.le]
  calc
    _ ≤ t*(t⁻¹*‖x‖) := by gcongr; exact ((R t).le_opNorm x).trans (by gcongr; exact complexPositive_bound hL p)
    _ = _ := by rw [←mul_assoc,mul_inv_cancel₀ p.ne',one_mul]

private theorem scaledShift_limit (x : IntervalCL2 L) : Tendsto (fun n => scaledShift hL n x) atTop (𝓝 x) := by
  let P := Linear.positiveFamily hL
  let F := (embedReal L).comp (ContinuousLinearMap.fst ℝ (IntervalL2 L) (IntervalL2 L))+
    Complex.I • (embedReal L).comp (ContinuousLinearMap.snd ℝ (IntervalL2 L) (IntervalL2 L))
  have assemble (u : IntervalCL2 L) : F (rePart L u,imPart L u)=u := by
    apply complex_ext <;> simp [F,re_complex_smul,im_complex_smul]
  let t (n : ℕ) := (n:ℝ)+1
  have H := F.continuous.continuousAt.tendsto.comp ((P.scaled_tendsto (rePart L x)).prodMk_nhds
    (P.scaled_tendsto (imPart L x)))
  rw [assemble] at H
  apply H.congr
  intro n
  change F (t n • P.R (t n) (rePart L x),t n • P.R (t n) (imPart L x))=_
  rw [←assemble (scaledShift hL n x)]
  congr 1
  ext1 <;> simp [scaledShift,complexPositiveResolvent,(complexify_parts ..).1,(complexify_parts ..).2,P,t]

theorem scaledShift_power_limit (m : ℕ) (x : IntervalCL2 L) :
    Tendsto (fun n => ((scaledShift hL n)^m) x) atTop (𝓝 x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let v := fun n => ((scaledShift hL n)^m) x
    have z : Tendsto (fun n => scaledShift hL n (v n-x)) atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun n => scaledShift_bound hL n (v n-x))
      simpa only [sub_self,norm_zero] using (ih.sub (tendsto_const_nhds (x:=x))).norm
    simpa only [map_sub,sub_add_cancel,zero_add,pow_succ',mul_apply_eq_comp] using
      z.add (scaledShift_limit hL x)

theorem scaledShift_commute (n : ℕ) {t : ℝ} (ht : 0<t) : Commute (scaledShift hL n) (R t) := by
  have c := positive_resolvents_commute hL ht (show 0<(n:ℝ)+1 by positivity)
  apply ContinuousLinearMap.ext
  intro x
  change ((n:ℝ)+1) • R _ (R t x)= R t (((n:ℝ)+1) • R _ x)
  rw [ContinuousLinearMap.map_smul_of_tower]
  exact congrArg (fun z => ((n:ℝ)+1) • z) (DFunLike.congr_fun c.eq x)

theorem scaledShift_range (n m : ℕ) (x : IntervalCL2 L) :
    ∃ f, KdVComplexIterate L m (((scaledShift hL n)^m) x) f := by
  let r := (n:ℝ)+1
  have hr : 0<r := by dsimp [r]; positivity
  let V := r • (1 + (1-r) • R r)
  have c : Commute (R 1) V := by
    ext1 u
    change R 1 (r • (u+(1-r) • R r u))=r • (R 1 u+(1-r) • R r (R 1 u))
    rw [ContinuousLinearMap.map_smul_of_tower,map_add,ContinuousLinearMap.map_smul_of_tower]
    exact congrArg (fun z => r • (R 1 u+(1-r) • z))
      (DFunLike.congr_fun (positive_resolvents_commute hL hr zero_lt_one).eq u)
  have split : scaledShift hL n=R 1*V := by
    ext1 u
    change r • R r u=R 1 (r • (u+(1-r) • R r u))
    rw [ContinuousLinearMap.map_smul_of_tower,map_add,ContinuousLinearMap.map_smul_of_tower]
    have eq := complexPositive_difference hL hr zero_lt_one u
    rw [←neg_sub r 1,neg_smul]
    exact congrArg (r • ·) (by abel_nf at eq ⊢; grind)
  let b := (V^m) x
  refine ⟨(S^m) b,(iterate_iff_regularized hL ..).mpr ?_⟩
  rw [split,c.mul_pow,mul_apply_eq_comp]
  exact DFunLike.congr_fun (((Commute.one_right (R 1)).sub_right (Commute.refl _)).pow_left m |>.pow_right m).eq b

theorem shift_fraction_commute {α : ℝ} (ha : α∈Ioo 0 1) (n : ℕ) :
    Commute (scaledShift hL n) (regularizedFraction hL α) := by
  let V := scaledShift hL n
  have c : Commute V S := (Commute.one_right _).sub_right (scaledShift_commute hL n zero_lt_one)
  have h := regularized_kernel_integrable hL ha
  ext1 x
  change V ((Real.sin (Real.pi*α)/Real.pi) • (∫ t in Ioi 0, regularizedKernel hL α t) x)=
    (Real.sin (Real.pi*α)/Real.pi) • (∫ t in Ioi 0, regularizedKernel hL α t) (V x)
  rw [ContinuousLinearMap.map_smul_of_tower,ContinuousLinearMap.integral_apply h,ContinuousLinearMap.integral_apply h]
  congr 1
  let U := V.restrictScalars ℝ
  have hx : IntegrableOn (fun t => regularizedKernel hL α t x) (Ioi 0) :=
    (ContinuousLinearMap.apply ℂ (IntervalCL2 L) x).integrable_comp h
  rw [show V (∫ t in Ioi 0, regularizedKernel hL α t x)=_ from (U.integral_comp_comm hx).symm]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  change V (t^(α-1) • R t (S x))=t^(α-1) • R t (S (V x))
  rw [ContinuousLinearMap.map_smul_of_tower]
  exact congrArg (fun z => t^(α-1) • z) (DFunLike.congr_fun ((scaledShift_commute hL n ht).mul_right c).eq x)

end KdVFull.Endpoints
