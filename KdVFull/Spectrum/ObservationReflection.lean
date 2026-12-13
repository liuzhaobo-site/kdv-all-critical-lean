module
public import KdVFull.Spectrum.ObservationDuality

@[expose] public section
noncomputable section
open Set MeasureTheory KdV
open scoped RealInnerProductSpace
namespace KdVFull.Spectrum

theorem reflection_preserves (L : ℝ) :
    MeasurePreserving (fun x : ℝ => L-x) (intervalMeasure L) (intervalMeasure L) := by
  have hp : MeasurePreserving (fun x : ℝ => L-x) volume volume := volume.measurePreserving_sub_left L
  have h := hp.restrict_preimage (measurableSet_Ioo (a := (0:ℝ)) (b := L))
  have e : (fun x : ℝ => L-x) ⁻¹' Ioo 0 L = Ioo 0 L := by ext x; change 0<L-x ∧ L-x<L ↔ 0<x ∧ x<L; constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  simpa only [e] using h

def reflectState (L : ℝ) : IntervalL2 L →ₗᵢ[ℝ] IntervalL2 L :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x => L-x) (reflection_preserves L)

theorem reflectState_ae {L : ℝ} (x : IntervalL2 L) :
    ⇑(reflectState L x) =ᵐ[intervalMeasure L] fun s => x (L-s) :=
  Lp.coeFn_compMeasurePreserving x (reflection_preserves L)

theorem reflectState_twice {L : ℝ} (x : IntervalL2 L) : reflectState L (reflectState L x)=x := by
  apply Lp.ext
  filter_upwards [reflectState_ae (reflectState L x),(reflection_preserves L).quasiMeasurePreserving.ae
    (reflectState_ae x)] with t h ht
  change reflectState L x (L-t)=x (L-(L-t)) at ht
  rw [h,ht,sub_sub_cancel]

theorem reflect_mem {L x : ℝ} (hx : x ∈ Icc 0 L) : L-x ∈ Icc 0 L :=
  ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩

/-- Reflection across both midpoints converts a forward homogeneous field
into the backward physical adjoint field on the same cylinder. -/
def reflectField {L : ℝ} (hL : 0 < L) (T : ℝ) (Y : Moment.ClassicalField L) : Moment.ClassicalField L where
  val t x := Y.val (T-t) (L-x)
  dt t x := -Y.dt (T-t) (L-x)
  dx t x := -Y.dx (T-t) (L-x)
  dxx t x := Y.dxx (T-t) (L-x)
  dxxx t x := -Y.dxxx (T-t) (L-x)
  time t x hx := by
    have hx' : L-x ∈ uIcc 0 L := uIcc_of_le hL.le ▸ reflect_mem (uIcc_of_le hL.le ▸ hx)
    simpa [Function.comp_def] using (Y.time (T-t) _ hx').comp t ((hasDerivAt_id t).const_sub T)
  space t x hx := by
    have hx' : L-x ∈ uIcc 0 L := uIcc_of_le hL.le ▸ reflect_mem (uIcc_of_le hL.le ▸ hx)
    obtain ⟨d1,d2,d3⟩ := Y.space (T-t) _ hx'
    have d := (hasDerivAt_id x).const_sub L
    exact ⟨by simpa [Function.comp_def] using d1.comp x d,
      by simpa [Function.comp_def,Pi.neg_def] using (d2.comp x d).neg,
      by simpa [Function.comp_def] using d3.comp x d⟩
  cont := Y.cont.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))
  contT := (Y.contT.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).neg
  contX t := ((Y.contX _).comp (continuous_const.sub continuous_id)).neg
  contXXX t := ((Y.contXXX _).comp (continuous_const.sub continuous_id)).neg

abbrev forward (L : ℝ) (hL : 0 < L) (t : ℝ) := (Linear.positiveFamily hL).homogeneous t

theorem forward_test_field {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (a : SmoothInput L) :
    ∃ Y : Moment.ClassicalField L, Continuous (Function.uncurry Y.dx) ∧
      (∀ t ∈ Icc 0 T, ⇑(forward L hL t (testState a)) =ᵐ[intervalMeasure L] Y.val t) ∧
      (∀ t ∈ Icc 0 T, Y.val t 0=0 ∧ Y.val t L=0 ∧ Y.dx t L=0) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, Y.dt t x+Y.dx t x+Y.dxxx t x=0) := by
  let R := Linear.positiveFamily hL
  let D := RegularSourceData.zero L T
  exact Linear.classicalField_exists hL hT R (R.initialOrbit hL hT.le a) D.field D.cont D.represents D.time D.contRate

end KdVFull.Spectrum
