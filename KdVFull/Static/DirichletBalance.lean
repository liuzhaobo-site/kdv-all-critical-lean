module
public import KdVFull.Static.DirichletPhysicalRate
public import KdVFull.Static.DirichletFH
public import KdVFull.Static.DirichletObstruction
public import KdVFull.Static.TimeRegularity

@[expose] public section
noncomputable section
open KdV Set MeasureTheory
open scoped Interval
namespace KdVFull.Static

/-- Lemma 3.1, including the closed time interval and a continuous L¹ forcing.
The eigenvalue and the normalized real Dirichlet eigenfunction are the actual
ordered spectrum of the time-dependent operator. -/
theorem forcedDirichletBalance {L T : ℝ} (hL : 0<L) (hT : 0<T) (j : ℕ)
    {a : ℝ → IntervalL2 L} {G : ℝ → SpatialL1 L}
    (en : EnergyTrajectory L T a) (law : DistributionLaw L T 3 a G) (hG : ContinuousOn G (Icc 0 T)) :
    let eig := fun t => orderedValue hL (a t) j
    let rhs := fun t => (4*eig t-1)*dirichletFluxCoefficient hL (a t) j + dirichletSourceFlux hL (a t) (G t) j
    ContDiffOn ℝ 1 eig (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt eig (rhs t) (Icc 0 T) t := by
  let eig := fun t => orderedValue hL (a t) j
  let rhs := fun t => (4*eig t-1)*dirichletFluxCoefficient hL (a t) j + dirichletSourceFlux hL (a t) (G t) j
  have ce := (orderedValueContinuous hL j).comp_continuousOn en.1
  have cf := (dirichletFlux_continuous hL j).comp_continuousOn en.1
  have cs := (dirichletSourceFlux_continuous hL j).comp_continuousOn (en.1.prodMk hG)
  have cr : ContinuousOn rhs (Icc 0 T) := (((ce.const_mul 4).sub continuousOn_const).mul cf).add cs
  obtain ⟨ac,p,sp,hd⟩ := orderedFH_trajectory hL hT j en law hG
  have ae : ∀ᵐ t ∂intervalMeasure T, deriv eig t = rhs t := by
    filter_upwards [sp,hd] with t ht he
    exact he.deriv.trans (dirichletRate_physical hL j (G t) ht)
  have aoc : ∀ᵐ t, t ∈ Ι 0 T → deriv eig t = rhs t := by
    rw [uIoc_of_le hT.le,←ae_restrict_iff' measurableSet_Ioc,←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae
  have allD (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt eig (rhs t) (Icc 0 T) t :=
    continuousBalanceFromAE hT.le ac cr aoc ht
  refine ⟨(contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)).mpr ⟨fun t ht => (allD t ht).differentiableWithinAt,?_⟩,allD⟩
  exact cr.congr (fun t ht => (allD t ht).derivWithin (uniqueDiffOn_Icc hT t ht))

theorem forcedDirichletBalance_integrals {L T : ℝ} (hL : 0<L) (hT : 0<T) (j : ℕ)
    {a : ℝ → IntervalL2 L} {G : ℝ → SpatialL1 L}
    (en : EnergyTrajectory L T a) (law : DistributionLaw L T 3 a G) (hG : ContinuousOn G (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T)
    (P : DirichletEigenProfile (a t) (orderedState hL (a t) j) (orderedValue hL (a t) j)) :
    HasDerivWithinAt (fun s => orderedValue hL (a s) j)
      ((4*orderedValue hL (a t) j-1)*(∫ x, a t x*deriv (fun z => P.value z^2) x ∂intervalMeasure L) +
       ∫ x, G t x*deriv (fun z => P.value z^2) x ∂intervalMeasure L) (Icc 0 T) t := by
  simpa only [dirichletFlux_integral hL (a t) j P,dirichletSourceFlux_integral hL (a t) (G t) j P]
    using (forcedDirichletBalance hL hT j en law hG).2 t ht

theorem unforcedDirichletBalance_proved : UnforcedDirichletBalance := by
  intro L T hL hT a en law j t ht
  have hd := (forcedDirichletBalance hL hT j en law continuousOn_const).2 t (Ioo_subset_Icc_self ht)
  change HasDerivWithinAt _ (_+dirichletSourceFlux hL (a t) 0 j) _ _ at hd
  rw [dirichletSourceFlux_zero,add_zero] at hd
  exact hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Theorem 1.1 for arbitrary energy-class distributional KdV trajectories. -/
theorem staticObstruction : Paper.StaticObstruction :=
  staticObstruction_of_spectralBalance unforcedDirichletBalance_proved

end KdVFull.Static

namespace KdVFull.Paper
open Static

/-- Literal forced spectral balance for each ordered eigenvalue and its
Dirichlet profile. The derivative is one-sided at both time endpoints. -/
def DirichletBalance : Prop :=
  ∀ {L T : ℝ} (hL : 0<L) (_ : 0<T) (j : ℕ) {a : ℝ → IntervalL2 L} {G : ℝ → SpatialL1 L},
    EnergyTrajectory L T a → DistributionLaw L T 3 a G → ContinuousOn G (Icc 0 T) →
    ContDiffOn ℝ 1 (fun t => orderedValue hL (a t) j) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∀ P : DirichletEigenProfile (a t) (orderedState hL (a t) j) (orderedValue hL (a t) j),
      HasDerivWithinAt (fun s => orderedValue hL (a s) j)
        ((4*orderedValue hL (a t) j-1)*(∫ x, a t x*deriv (fun z => P.value z^2) x ∂intervalMeasure L) +
         ∫ x, G t x*deriv (fun z => P.value z^2) x ∂intervalMeasure L) (Icc 0 T) t

theorem dirichlet_balance : DirichletBalance := by
  intro L T hL hT j a G en law hG
  exact ⟨(forcedDirichletBalance hL hT j en law hG).1,
    fun _ ht => forcedDirichletBalance_integrals hL hT j en law hG ht⟩

theorem static_obstruction : StaticObstruction := Static.staticObstruction
end KdVFull.Paper
