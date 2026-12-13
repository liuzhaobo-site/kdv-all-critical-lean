module
public import KdVFull.Spectrum.ObservationLoopPorts
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section
noncomputable section
open Set MeasureTheory KdV ContinuousLinearMap
open scoped ContDiff Convolution RealInnerProductSpace
namespace KdVFull.Spectrum
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Full-line convolution of the zero extension of a temporal profile. -/
def loopAverage (S : ℝ) (k : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :=
  ∫ s, k (t-s) • f s ∂intervalMeasure S

omit [CompleteSpace E] in
theorem loopAverage_eq (S : ℝ) (k : ℝ → ℝ) (f : ℝ → E) :
    loopAverage S k f = k ⋆[lsmul ℝ ℝ,volume] ((Ioo 0 S).indicator f) := by
  rw [← convolution_flip]
  ext t
  rw [convolution_def]
  change (∫ s in Ioo 0 S, k (t-s) • f s) = ∫ s, k (t-s) • (Ioo 0 S).indicator f s
  rw [← integral_indicator measurableSet_Ioo]
  exact integral_congr_ae (ae_of_all _ (fun s => by by_cases h : s∈Ioo 0 S <;> simp [h]))

omit [CompleteSpace E] in
theorem loopAverage_deriv {S : ℝ} {k : ℝ → ℝ} {f : ℝ → E} (ck : ContDiff ℝ ∞ k)
    (hk : HasCompactSupport k) (hf : Integrable f (intervalMeasure S)) (t : ℝ) :
    HasDerivAt (loopAverage S k f) (loopAverage S (deriv k) f t) t := by
  rw [loopAverage_eq,loopAverage_eq]
  exact hk.hasDerivAt_convolution_left _ (ck.of_le (by simp))
    (((integrable_indicator_iff measurableSet_Ioo).mpr hf).locallyIntegrable) t

def kernelJet (k : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => k
  | n+1 => deriv (kernelJet k n)

theorem kernelJet_regular {k : ℝ → ℝ} (ck : ContDiff ℝ ∞ k) (hk : HasCompactSupport k) (n : ℕ) :
    ContDiff ℝ ∞ (kernelJet k n) ∧ HasCompactSupport (kernelJet k n) ∧ tsupport (kernelJet k n) ⊆ tsupport k := by
  induction n with
  | zero => exact ⟨ck,hk,Subset.rfl⟩
  | succ n ih => exact ⟨(contDiff_infty_iff_deriv.mp ih.1).2,ih.2.1.deriv,tsupport_deriv_subset.trans ih.2.2⟩

/-- A sufficiently narrow positive normalized mollifier retains a prescribed
nonzero interior Hilbert-space state of a continuous orbit. -/
theorem return_mollifier {S : ℝ} (hS : 0<S) {y : ℝ → E} (cy : Continuous y) (hn : y (S/4)≠0) :
    ∃ b : ContDiffBump (0:ℝ), b.rOut ≤ S/8 ∧ loopAverage S (b.normed volume) y (S/4)≠0 := by
  let a := S/4
  have hd : 0<‖y a‖ := norm_pos_iff.mpr hn
  obtain ⟨δ,hδ,control⟩ := Metric.continuousAt_iff.mp (cy.continuousAt (x := a)) (‖y a‖/2) (half_pos hd)
  let r := min δ (S/8)
  have hr : 0<r := lt_min hδ (by positivity)
  let b : ContDiffBump (0:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have rS : b.rOut≤S/8 := min_le_right .. 
  have ha : a∈Ioo 0 S := ⟨by dsimp [a]; positivity,by dsimp [a]; linarith⟩
  let f := (Ioo 0 S).indicator y
  have h := b.dist_normed_convolution_le (μ := volume) (g := f) (x₀ := a)
    (cy.aestronglyMeasurable.indicator measurableSet_Ioo) (ε := ‖y a‖/2) (by
      intro x hx
      have dist := Metric.mem_ball.mp hx
      have close := control (dist.trans_le (show b.rOut≤δ from min_le_left ..))
      rw [Real.dist_eq,abs_lt] at dist
      have xx : x∈Ioo 0 S := by dsimp [a] at dist; constructor <;> linarith [dist.1,dist.2,rS]
      simpa only [f,indicator_of_mem xx,indicator_of_mem ha] using close.le)
  refine ⟨b,rS,fun hz => ?_⟩
  rw [loopAverage_eq] at hz
  change (b.normed volume ⋆[lsmul ℝ ℝ,volume] f) a=0 at hz
  rw [hz,show f a=y a from indicator_of_mem ha _,dist_zero_left] at h
  linarith

end KdVFull.Spectrum
