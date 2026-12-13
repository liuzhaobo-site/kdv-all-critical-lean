module
public import KdVFull.Static.DualTests
public import KdVFull.Static.DirichletRegularity
public import KdV.Control.WeakLimit
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section
noncomputable section
open Set MeasureTheory KdV
open scoped RealInnerProductSpace
namespace KdVFull.Static

theorem profileTopMem {L : ℝ} (hL : 0 ≤ L) (v : OnSegment L ℝ) :
    MemLp (flattenProfile hL v) ⊤ (intervalMeasure L) :=
  memLp_top_of_bound (v.continuous.comp continuous_projIcc).aestronglyMeasurable ‖v‖
    (.of_forall fun x => v.norm_coe_le_norm (projIcc 0 L hL x))

def profileTop {L : ℝ} (hL : 0 ≤ L) : OnSegment L ℝ →L[ℝ] Lp ℝ ⊤ (intervalMeasure L) := by
  let A : OnSegment L ℝ →ₗ[ℝ] Lp ℝ ⊤ (intervalMeasure L) := {
    toFun := fun f => (profileTopMem hL f).toLp _
    map_add' := fun f g => (profileTopMem hL f).toLp_add (profileTopMem hL g)
    map_smul' := fun c f => (profileTopMem hL f).toLp_const_smul c }
  apply A.mkContinuous ‖Lp.const ⊤ (intervalMeasure L) (1:ℝ)‖
  intro f
  let v := Lp.const ⊤ (intervalMeasure L) (1:ℝ)
  calc
    ‖A f‖ ≤ ‖‖f‖ • v‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [(profileTopMem hL f).coeFn_toLp,Lp.coeFn_smul ‖f‖ v,
        Lp.coeFn_const ⊤ (intervalMeasure L) (1:ℝ)] with x hx hs hv
      change ‖((profileTopMem hL f).toLp _) x‖ ≤ _ 
      change v x = 1 at hv
      rw [hx,hs]
      simpa only [flattenProfile,Pi.smul_apply,hv,smul_eq_mul,mul_one,norm_norm] using
        f.norm_coe_le_norm (projIcc 0 L hL x)
    _ = _ := by rw [norm_smul,Real.norm_of_nonneg (norm_nonneg f),mul_comm]

abbrev mulForm := ContinuousLinearMap.mul ℝ ℝ

def squareL1 {L : ℝ} (a : IntervalL2 L) : SpatialL1 L :=
  mulForm.holderL (intervalMeasure L) 2 2 1 a a

theorem squareL1_continuous (L : ℝ) : Continuous (@squareL1 L) :=
  (mulForm.holderL (intervalMeasure L) 2 2 1).continuous₂.comp (continuous_id.prodMk continuous_id)

theorem squareL1_ae {L : ℝ} (a : IntervalL2 L) : ⇑(squareL1 a) =ᵐ[intervalMeasure L] fun x => (a x)^2 := by
  simpa only [squareL1,ContinuousLinearMap.holderL_apply_apply,pow_two,mulForm,
    ContinuousLinearMap.mul_apply'] using
    mulForm.coeFn_holder (r := 1) a a

def gradientPair {L : ℝ} (hL : 0 ≤ L) : SpatialL1 L →L[ℝ] StrongDual ℝ (IntervalL2 L) :=
  (ContinuousLinearMap.compL ℝ (IntervalL2 L) (Lp ℝ ⊤ (intervalMeasure L)) ℝ).flip
    ((profileTop hL).comp (primitiveProfileCLM hL)) ∘L
    (mulForm.lpPairing (intervalMeasure L) 1 ⊤)

/-- Spatial testing uses the second derivative as the Hilbert coordinate.
The displayed extension is defined on all L² second derivatives; its
restriction to clamped functions is the distributional time derivative. -/
def potentialRate {L : ℝ} (hL : 0 ≤ L) (β : ℝ) (a p : IntervalL2 L) (G : SpatialL1 L) :
    StrongDual ℝ (IntervalL2 L) :=
  (innerSL ℝ a).comp (primitiveCLM hL) + gradientPair hL (β • squareL1 a - G) - innerSL ℝ p

private theorem onInterval_memLp {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    {f : ℝ → E} (h : ContinuousOn f (Icc 0 T)) :
    MemLp f 2 (intervalMeasure T) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  apply MemLp.of_bound ((h.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  exact hC x (Ioo_subset_Icc_self hx)

/-- The actual PDE rate is square Bochner-integrable in time, for an
arbitrary continuous L¹ flux and an energy trajectory. -/
theorem potentialRate_memLp {L T : ℝ} (hL : 0 ≤ L) (β : ℝ)
    {u p : ℝ → IntervalL2 L} {G : ℝ → SpatialL1 L}
    (hu : ContinuousOn u (Icc 0 T)) (hp : MemLp p 2 (intervalMeasure T))
    (hG : ContinuousOn G (Icc 0 T)) :
    MemLp (fun t => potentialRate hL β (u t) (p t) (G t)) 2 (intervalMeasure T) := by
  let A := (ContinuousLinearMap.compL ℝ _ _ ℝ).flip (primitiveCLM hL)
  have c₁ : ContinuousOn (fun t => (innerSL ℝ (u t)).comp (primitiveCLM hL)) (Icc 0 T) :=
    A.continuous.comp_continuousOn ((innerSL ℝ).continuous.comp_continuousOn hu)
  have c₂ := (gradientPair hL).continuous.comp_continuousOn
    ((((squareL1_continuous L).comp_continuousOn hu).const_smul β).sub hG)
  exact (onInterval_memLp (c₁.add c₂)).sub ((innerSL ℝ).comp_memLp' hp)

private theorem primitive_test {L : ℝ} (hL : 0 ≤ L) (v : SmoothInput L) :
    primitiveCLM hL (testState (testDerivative v)) = testState v := by
  obtain ⟨w,hv,hd⟩ := testInFormDomain hL v
  change primitiveCLM hL w.val = testState v at hv
  rwa [hd] at hv

theorem potentialRate_test {L : ℝ} (hL : 0 ≤ L) (β : ℝ) (a p : IntervalL2 L)
    (G : SpatialL1 L) (v : SmoothInput L) :
    potentialRate hL β a p G (testState (testDerivative (testDerivative v))) =
      dualSpatialRate β a p G v := by
  let d := testDerivative v
  let dd := testDerivative d
  let w := testState dd
  have prim : primitiveCLM hL w = testState d := primitive_test hL d
  have hp : ⇑(profileTop hL (primitiveProfileCLM hL w)) =ᵐ[intervalMeasure L] d := by
    have h1 := (profileTopMem hL (primitiveProfileCLM hL w)).coeFn_toLp
    have h2 := profileToLp_ae hL (primitiveProfileCLM hL w)
    change ⇑(primitiveCLM hL w) =ᵐ[intervalMeasure L] _ at h2
    rw [prim] at h2
    exact h1.trans (h2.symm.trans (smooth_memLp d).coeFn_toLp)
  have fval : ⇑(β • squareL1 a-G) =ᵐ[intervalMeasure L] fun x => β*(a x)^2-G x := by
    filter_upwards [Lp.coeFn_sub (β • squareL1 a) G,Lp.coeFn_smul β (squareL1 a),squareL1_ae a]
      with x hx hy hz
    simp only [hx,Pi.sub_apply,hy,Pi.smul_apply,smul_eq_mul,hz]
  have e : gradientPair hL (β • squareL1 a-G) w =
      ∫ x, (β*(a x)^2-G x)*d x ∂intervalMeasure L := by
    change mulForm.lpPairing _ 1 ⊤ _ (profileTop hL (primitiveProfileCLM hL w)) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hp,fval] with x hx hy
    change ((β • squareL1 a-G : SpatialL1 L) x) *
      ((profileTop hL (primitiveProfileCLM hL w)) x) = _
    rw [hx,hy]
  change ⟪a,primitiveCLM hL w⟫ + gradientPair hL _ w - ⟪p,w⟫ = _
  have hd : ⟪testState d,a⟫ = ∫ x, a x*d x ∂intervalMeasure L :=
    intervalInner_eq (testState d) a (smooth_memLp d).coeFn_toLp
  have hdd : ⟪w,p⟫ = ∫ x, p x*dd x ∂intervalMeasure L :=
    intervalInner_eq w p (smooth_memLp dd).coeFn_toLp
  rw [prim,e,real_inner_comm (testState d) a,real_inner_comm w p,hd,hdd]
  unfold dualSpatialRate
  have flip : (∫ x, p x*dd x ∂intervalMeasure L) = ∫ x, dd x*p x ∂intervalMeasure L :=
    integral_congr_ae (ae_of_all _ (fun x => mul_comm _ _))
  rw [flip]
  ring
end KdVFull.Static
