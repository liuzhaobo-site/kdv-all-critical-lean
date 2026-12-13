module
public import KdVFull.Rotating.PositiveTimeTests

@[expose] public section
noncomputable section
open Set MeasureTheory KdV KdVFull.Linear
open scoped ContDiff RealInnerProductSpace
namespace KdVFull.Rotating
variable {L S : ℝ} {χ : SmoothInput L}

def portLoad (W : PositiveAdjoint χ) (a da : ℝ) (d : KernelData L) :=
  d.1*(a*W.p L)+(da*⟪W.state,d.2.1⟫+a*(⟪W.state,d.2.1⟫-⟪testState χ,d.2.1⟫)+a*⟪W.state,d.2.2⟫)

private theorem integrable_parts (W : PositiveAdjoint χ) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    {y : ℝ → IntervalL2 L} (cy : ContinuousOn y (Icc 0 S)) (u : IntervalL2 S) (q : KdVForcing L S) :
    Integrable (fun t => u t*(a t*W.p L)) (intervalMeasure S) ∧
    Integrable (fun t => deriv a t*⟪W.state,y t⟫+a t*(⟪W.state,y t⟫-⟪testState χ,y t⟫)+
      a t*⟪W.state,q t⟫) (intervalMeasure S) := by
  have h₁ : MemLp (fun t => a t*W.p L) 2 (intervalMeasure S) := segment_memLp _ (ha.continuous.mul continuous_const)
  have h₂ : MemLp (deriv a) 2 (intervalMeasure S) := segment_memLp _ (contDiff_infty_iff_deriv.mp ha).2.continuous
  have h₃ : MemLp a 2 (intervalMeasure S) := segment_memLp _ ha.continuous
  have h₄ := (innerSL ℝ W.state).integrable_comp (memLp_one_iff_integrable.mp (Lp.memLp q))
  exact ⟨(Lp.memLp u).integrable_mul h₁,((h₂.integrable_mul
    (continuousOn_interval_memLp (continuousOn_const.inner cy))).add
    (h₃.integrable_mul (continuousOn_interval_memLp ((continuousOn_const.inner cy).sub
      (continuousOn_const.inner cy))))).add
    ((segment_memLp (T := S) ⊤ ha.continuous).integrable_mul (memLp_one_iff_integrable.mpr h₄))⟩

theorem port_integrable (W : PositiveAdjoint χ) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    {y : ℝ → IntervalL2 L} (cy : ContinuousOn y (Icc 0 S)) (u : IntervalL2 S) (q : KdVForcing L S) :
    Integrable (fun t => portLoad W (a t) (deriv a t) (u t,y t,q t)) (intervalMeasure S) :=
  (integrable_parts W ha cy u q).1.add (integrable_parts W ha cy u q).2

theorem port_identity (W : PositiveAdjoint χ) (hL : 0 < L) (hS : 0 < S)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (aS : a S=0) {y : ℝ → IntervalL2 L}
    (cy : ContinuousOn y (Icc 0 S)) {x₀ : IntervalL2 L} {u : IntervalL2 S} {q : KdVForcing L S}
    (h0 : x₀=0 ∨ a 0=0) (H : ForcedWeak L S (x₀,u) q y) :
    (∫ t, portLoad W (a t) (deriv a t) (u t,y t,q t) ∂intervalMeasure S)=0 := by
  let φ := W.timeTest a
  have J := H φ (W.test hL ha aS)
  have I : (∫ x,x₀ x*φ (0,x) ∂intervalMeasure L)=0 := by
    rcases h0 with rfl|he
    · exact integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 2 (intervalMeasure L)).mono
        (fun x hx => by simp only [hx,Pi.zero_apply,zero_mul]))
    · simp [φ,PositiveAdjoint.timeTest,he]
  change (∫ x,x₀ x*φ (0,x) ∂intervalMeasure L)+(∫ t,u t*dxField L 1 φ t L ∂intervalMeasure S)+_=0 at J
  rw [I,zero_add] at J
  unfold portLoad
  rw [integral_add (integrable_parts W ha cy u q).1 (integrable_parts W ha cy u q).2]
  refine Eq.trans (congrArg₂ (·+·) ?_ ?_) J
  · exact integral_congr_ae (ae_of_all _ (fun t => congrArg (u t* ·) (W.spatial_rate hL a t L ⟨hL.le,le_rfl⟩).1.symm))
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    let v := fun x => dtField S φ t x+dxField L 1 φ t x+dxField L 3 φ t x
    have iv := interval_mul_integrable W.state (y t) W.state_ae
    have ic := interval_mul_integrable (testState χ) (y t) (smooth_memLp χ).coeFn_toLp
    have hv : Integrable (fun x => y t x*v x) (intervalMeasure L) := by
      apply ((iv.const_mul (deriv a t)).add ((iv.sub ic).const_mul (a t))).congr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      obtain ⟨dx,dxxx⟩ := W.spatial_rate hL a t x (Ioo_subset_Icc_self hx)
      have dt : dtField S φ t x = deriv a t*W.w x := by
        change derivWithin (fun s => a s*W.w x) (Icc 0 S) t = _
        exact ((ha.differentiable (by simp) t).hasDerivAt.mul_const _).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc hS t (Ioo_subset_Icc_self ht))
      dsimp only [v,φ,Pi.add_apply,Pi.sub_apply] at *
      rw [dt,dx,dxxx]
      ring
    have iw := interval_mul_integrable W.state (q t) W.state_ae
    have eq := probe_value hL hS W y a ha ht
    have qq : ⟪W.state,q t⟫ = ∫ x, q t x*W.w x ∂intervalMeasure L := intervalInner_eq W.state (q t) W.state_ae
    rw [eq,qq,← integral_const_mul]
    rw [← integral_add hv (iw.const_mul _)]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by dsimp [φ,PositiveAdjoint.timeTest]; ring)

end KdVFull.Rotating
