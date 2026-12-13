module
public import KdVFull.Static.DirichletRegularity
public import KdV.Control.PreparationRadius
public import KdV.Control.WeakLimit

@[expose] public section
noncomputable section
open Set MeasureTheory KdV intervalIntegral
open scoped ContDiff
namespace KdVFull.Static

/-- The primitive of a zero-mean compact test again has support strictly
inside the open physical interval. -/
theorem compact_antiderivative {L : ℝ} (hL : 0 < L) (g : SmoothInput L)
    (hg : (∫ x in 0..L, g x) = 0) : ∃ φ : SmoothInput L, deriv φ = g := by
  let F := fun t : ℝ => ∫ x in 0..t, g x
  have hD (t : ℝ) : HasDerivAt F (g t) t :=
    integral_hasDerivAt_right (g.contDiff.continuous.intervalIntegrable _ _)
      g.contDiff.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter g.contDiff.continuous.continuousAt
  have hd : deriv F = g := funext fun t => (hD t).deriv
  have hc : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.mpr
    ⟨fun t => (hD t).differentiableAt, hd ▸ g.contDiff⟩
  let S := insert (L/2) (tsupport g)
  have hS : IsCompact S := g.hasCompactSupport.insert _
  have hs : S ⊆ Ioo 0 L := by
    rintro t (ht|ht)
    · subst t; exact ⟨by linarith,by linarith⟩
    · exact g.tsupport_subset ht
  obtain ⟨a,ha⟩ := hS.exists_isLeast (insert_nonempty ..)
  obtain ⟨b,hb⟩ := hS.exists_isGreatest (insert_nonempty ..)
  have left {t : ℝ} (ht : t < a) : F t = 0 := by
    calc
      _ = ∫ x in 0..t, (0:ℝ) := integral_congr (fun x hx =>
        image_eq_zero_of_notMem_tsupport (fun hxg =>
          (not_le_of_gt (lt_of_le_of_lt hx.2 (max_lt (hs ha.1).1 ht)))
            (ha.2 (mem_insert_of_mem _ hxg))))
      _ = 0 := by simp
  have right {t : ℝ} (ht : b < t) : F t = 0 := by
    have hi : (∫ x in L..t, g x) = 0 := calc
      _ = ∫ x in L..t, (0:ℝ) := integral_congr (fun x hx =>
        image_eq_zero_of_notMem_tsupport (fun hxg =>
          (not_le_of_gt (lt_of_lt_of_le (lt_min (hs hb.1).2 ht) hx.1))
            (hb.2 (mem_insert_of_mem _ hxg))))
      _ = 0 := by simp
    dsimp [F]
    rw [← integral_add_adjacent_intervals (g.contDiff.continuous.intervalIntegrable 0 L)
      (g.contDiff.continuous.intervalIntegrable L t),hg,hi,zero_add]
  have hsup : tsupport F ⊆ Icc a b := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    exact ⟨le_of_not_gt (fun h => ht (left h)),le_of_not_gt (fun h => ht (right h))⟩
  exact ⟨⟨F,hc,isCompact_Icc.of_isClosed_subset (isClosed_tsupport F) hsup,
    hsup.trans (fun _ hx => ⟨(hs ha.1).1.trans_le hx.1,hx.2.trans_lt (hs hb.1).2⟩)⟩,hd⟩

def clampedSecond {L : ℝ} (hL : 0 ≤ L) : Submodule ℝ (IntervalL2 L) :=
  (rightTraceCLM hL).ker ⊓ ((rightTraceCLM hL).comp (primitiveCLM hL)).ker

private theorem stateDerivative {L : ℝ} (hL : 0 ≤ L) (v : SmoothInput L) :
    primitiveCLM hL (testState (testDerivative v)) = testState v ∧
    rightTraceCLM hL (testState (testDerivative v)) = 0 := by
  obtain ⟨g,hv,hd⟩ := testInFormDomain hL v
  have ht := g.property
  change rightTraceCLM hL g.val = 0 at ht
  change primitiveCLM hL g.val = testState v at hv
  change g.val = testState (testDerivative v) at hd
  rw [hd] at hv ht
  exact ⟨hv,ht⟩

private theorem trace_test {L : ℝ} (hL : 0 ≤ L) (v : SmoothInput L) :
    rightTraceCLM hL (testState v) = ∫ x in 0..L, v x := by
  rw [rightTraceCLM,integralAt_eq]
  simp only [integral_of_le hL,integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.integral_congr_ae (smooth_memLp v).coeFn_toLp

private theorem twice_primitive {L : ℝ} (hL : 0 < L) (g : SmoothInput L)
    (hg : testState g ∈ clampedSecond hL.le) :
    ∃ v : SmoothInput L, testState (testDerivative (testDerivative v)) = testState g := by
  obtain ⟨s,h₁⟩ := compact_antiderivative hL g ((trace_test hL.le g).symm.trans hg.1)
  have ds : testDerivative s = g := by ext x; exact congrFun h₁ x
  have ps := (stateDerivative hL.le s).1
  rw [ds] at ps
  obtain ⟨v,h₂⟩ := compact_antiderivative hL s (by
    rw [←trace_test hL.le,←ps]
    exact hg.2)
  have dv : testDerivative v = s := by ext x; exact congrFun h₂ x
  exact ⟨v,by rw [dv,ds]⟩

private theorem testState_sub {L : ℝ} (u v : SmoothInput L) :
    testState (u-v) = testState u-testState v :=
  Lp.ext ((smooth_memLp (u-v)).coeFn_toLp.trans
    ((((smooth_memLp u).coeFn_toLp.symm.sub (smooth_memLp v).coeFn_toLp.symm)).trans
      (Lp.coeFn_sub ..).symm))

/-- Characterize the closure of second derivatives of genuine smooth
compact tests by the two endpoint conditions on their primitives. -/
theorem clampedSecond_density {L : ℝ} (hL : 0 < L) :
    closure (range (fun v : SmoothInput L => testState (testDerivative (testDerivative v)))) =
      (clampedSecond hL.le : Set (IntervalL2 L)) := by
  let S := rightTraceCLM hL.le
  let J := primitiveCLM hL.le
  let H := S.comp J
  have closed : IsClosed (clampedSecond hL.le : Set (IntervalL2 L)) :=
    S.isClosed_ker.inter H.isClosed_ker
  apply le_antisymm
  · apply closure_minimal _ closed
    rintro _ ⟨v,rfl⟩
    exact ⟨(stateDerivative hL.le (testDerivative v)).2,by
      change S (J _) = 0
      rw [show J (testState (testDerivative (testDerivative v))) = _ from
        (stateDerivative hL.le (testDerivative v)).1]
      exact (stateDerivative hL.le v).2⟩
  · obtain ⟨η,ed,ec,es,em,_⟩ := KdV.Spectrum.normalized_direction hL (v := fun _ => (1:ℝ))
      continuous_const (by simp [hL.ne'])
    let e : SmoothInput L := ⟨η,ed,ec,es⟩
    let f := testDerivative e
    have se : S (testState e) = 1 := by
      rw [show S (testState e) = ∫ x in 0..L, e x from trace_test hL.le e]
      change (∫ x in 0..L, η x) = 1
      simpa only [mul_one] using em
    have sf : S (testState f) = 0 := (stateDerivative hL.le e).2
    have hf : H (testState f) = 1 := by
      change S (J (testState (testDerivative e))) = 1
      rw [show J (testState (testDerivative e)) = _ from (stateDerivative hL.le e).1,se]
    let correct := fun b : IntervalL2 L =>
      b - S b • testState e - (H b-S b*H (testState e)) • testState f
    have cc : Continuous correct := by dsimp [correct]; fun_prop
    have ker (b) : correct b ∈ clampedSecond hL.le := by
      change S (correct b)=0 ∧ H (correct b)=0
      simp only [correct,map_sub,map_smul,smul_eq_mul,se,sf,hf,mul_one,mul_zero,sub_self]
      exact ⟨trivial,trivial⟩
    intro b hb
    have idb : correct b = b := by
      obtain ⟨sb,hb'⟩ := hb
      change S b = 0 at sb
      change H b = 0 at hb'
      simp [correct,sb,hb']
    rw [←idb]
    apply closure_mono _ (mem_closure_image cc.continuousAt (smoothControls_dense L b))
    rintro _ ⟨z,⟨g,hg⟩,rfl⟩
    have ez : z = testState g := Lp.ext (hg.trans (smooth_memLp g).coeFn_toLp.symm)
    let v := g - S z • e - (H z-S z*H (testState e)) • f
    have cv : testState v = correct z := by
      simp only [v,testState_sub,testState_smul,correct,←ez]
    obtain ⟨w,hw⟩ := twice_primitive hL v (cv ▸ ker z)
    exact ⟨w,hw.trans cv⟩
end KdVFull.Static
