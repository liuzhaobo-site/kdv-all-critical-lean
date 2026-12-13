module
public import KdVFull.Static.DirichletContinuity
public import KdVFull.Static.EnergyDistribution

@[expose] public section
noncomputable section
open KdV Set MeasureTheory
open scoped RealInnerProductSpace
namespace KdVFull.Static

/-- The coefficient B in the scalar spectral balance, in L² coordinates. -/
def dirichletFluxCoefficient {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (j : ℕ) : ℝ :=
  let d := (orderedGradient hL a j).val
  2*⟪a, spatialProductCLM hL.le d d⟫

theorem orderedGradient_profile_ae {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (j : ℕ)
    (P : DirichletEigenProfile a (orderedState hL a j) (orderedValue hL a j)) :
    ⇑(orderedGradient hL a j).val =ᵐ[intervalMeasure L] P.slope := by
  let d := orderedGradient hL a j
  have h := (formState_dirichlet d).weak hL
  rw [show formState hL.le d = _ from (orderedGradient_spec hL a j).1] at h
  have cm : MemLp P.slope 2 (intervalMeasure L) := continuousOn_interval_memLp P.slopeContinuous.continuousOn
  have cv : Continuous P.value := continuous_iff_continuousAt.mpr (fun x => (P.derivative x).continuousAt)
  apply HasIntervalWeakDeriv.unique (Lp.memLp d.val) cm (h.congr_ae P.represents (ae_eq_refl _))
  apply (weakDeriv_iff_primitive hL (continuousOn_interval_memLp cv.continuousOn) cm).mpr
  refine ⟨P.value 0,.of_forall (fun x => ?_)⟩
  change P.value x = P.value 0+∫ t in 0..x,P.slope t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => P.derivative t)
    (P.slopeContinuous.intervalIntegrable 0 x)]
  ring

/-- Identification with the integral of the ordinary spatial derivative of φ². -/
theorem dirichletFlux_integral {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (j : ℕ)
    (P : DirichletEigenProfile a (orderedState hL a j) (orderedValue hL a j)) :
    dirichletFluxCoefficient hL a j =
      ∫ x, a x * deriv (fun z => P.value z ^ 2) x ∂intervalMeasure L := by
  let d := orderedGradient hL a j
  change 2*⟪a,potentialTimesState hL.le d.val d⟫ = _
  rw [L2.inner_def,← integral_const_mul]
  have he := potentialTimesState_ae hL.le d.val d
  rw [show formState hL.le d = _ from (orderedGradient_spec hL a j).1] at he
  apply integral_congr_ae
  filter_upwards [he,P.represents,orderedGradient_profile_ae hL a j P] with x hm hp hd
  rw [Real.inner_apply,hm,hp,hd]
  change _ = a x * deriv (P.value ^ 2) x
  rw [((P.derivative x).pow 2).deriv]
  ring

theorem dirichletFlux_continuous {L : ℝ} (hL : 0 < L) (j : ℕ) :
    Continuous (fun a : IntervalL2 L => dirichletFluxCoefficient hL a j) := by
  have g := continuous_subtype_val.comp (orderedJetContinuous hL j).snd.fst
  exact continuous_const.mul (continuous_id.inner (((spatialProductCLM hL.le).continuous.comp g).clm_apply g))

/-- On the unit potential ball, the coefficient is O(‖a‖) uniformly for the fixed index j. -/
theorem dirichletFlux_unitBound {L : ℝ} (hL : 0 < L) (j : ℕ) :
    ∃ F > (0:ℝ), ∀ a : IntervalL2 L, ‖a‖ ≤ 1 → |dirichletFluxCoefficient hL a j| ≤ F*‖a‖ := by
  obtain ⟨Q,hQ,H⟩ := orderedH2BoundOnBall hL j zero_le_one
  refine ⟨2*Real.sqrt L*Q^2+1,by positivity,?_⟩
  intro a ha
  let d := (orderedGradient hL a j).val
  have hg : ‖d‖ ≤ Q := by
    have hh := H a ha
    linarith [norm_nonneg (orderedState hL a j),norm_nonneg (orderedSecond hL a j)]
  have hsp : ‖spatialProductCLM hL.le d d‖ ≤ Real.sqrt L * Q^2 := by
    apply (primitiveProduct_bound hL.le d d).trans
    rw [mul_assoc,pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hg hg (norm_nonneg _) hQ) (Real.sqrt_nonneg _)
  change |2*⟪a,spatialProductCLM hL.le d d⟫| ≤ _
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hi := (abs_real_inner_le_norm a (spatialProductCLM hL.le d d)).trans
    (mul_le_mul_of_nonneg_left hsp (norm_nonneg a))
  nlinarith [norm_nonneg a]

end KdVFull.Static
