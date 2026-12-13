module
public import KdVFull.Static.DirichletBump
public import KdVFull.Static.DirichletFlux
public import KdVFull.Static.MinMax
public import KdVFull.Static.Propagation
public import KdVFull.Endpoints.PaperStatements

@[expose] public section
noncomputable section
open KdV Set
namespace KdVFull.Static

/-- The unforced specialization of the time derivative in Lemma 3.1. -/
def UnforcedDirichletBalance : Prop :=
  ∀ {L T : ℝ} (hL : 0 < L) (_ : 0 < T) (a : ℝ → IntervalL2 L),
    EnergyTrajectory L T a → DistributionLaw L T 3 a 0 → ∀ j t, t ∈ Ioo 0 T →
    HasDerivAt (fun s => orderedValue hL (a s) j)
      ((4*orderedValue hL (a t) j-1)*dirichletFluxCoefficient hL (a t) j) t

/-- The paper numbers the first Dirichlet eigenvalue by one. -/
theorem orderedCriticalFree (n : ℕ) (hn : 0 < n) (hL : 0 < 2*Real.pi*n) :
    orderedValue hL 0 (n-1) = 1/4 := by
  have hj : ((n-1:ℕ):ℝ)+1 = (n:ℝ) := by exact_mod_cast Nat.sub_add_cancel (show 1 ≤ n from hn)
  rw [orderedValue_free,freeFrequency,hj]
  exact freeDirichletThreshold n hn

/-- Both qualitative barriers hold without a size assumption. The constant C
in the quantitative barrier is chosen independently of the bump direction. -/
theorem staticObstruction_of_spectralBalance (law : UnforcedDirichletBalance) :
    Paper.StaticObstruction := by
  intro n hn
  let L : ℝ := 2*Real.pi*n
  let j := n-1
  have hL : 0 < L := by dsimp [L]; positivity
  have free : orderedValue hL 0 j = 1/4 := orderedCriticalFree n hn hL
  obtain ⟨F,hF,hflux⟩ := dirichletFlux_unitBound hL j
  obtain ⟨K,hK,lip⟩ := orderedValueLipschitz hL j zero_le_one
  refine ⟨4*F,by positivity,?_⟩
  intro ψ hψ hnψ
  obtain ⟨δ,hδ,shift⟩ := orderedValue_bump hL j ψ hψ hnψ
  refine ⟨(δ/6)/(K+1),by positivity,?_⟩
  intro ρ hρ T hT y hy
  let a : ℝ → IntervalL2 L := fun t => (6:ℝ)⁻¹ • y t
  let e := fun t => orderedValue hL (a t) j
  let B := fun t => dirichletFluxCoefficient hL (a t) j
  have hp := unforced_potential_of_distribution hL.le hT.le hy
  have he : ContinuousOn e (Icc 0 T) := (orderedValueContinuous hL j).comp_continuousOn hp.1.1
  have hb : ContinuousOn B (Icc 0 T) := (dirichletFlux_continuous hL j).comp_continuousOn hp.1.1
  have hd : ∀ t ∈ Ioo 0 T, HasDerivAt e ((4*e t-1)*B t) t :=
    law hL hT a hp.1 hp.2 j
  have atZero (t : ℝ) (ht : y t = 0) : e t = 1/4 := by simpa [e,a,ht] using free
  have atBump (t : ℝ) (ht : y t = ρ • testState ψ) : e t ≤ 1/4-(δ/6)*ρ := by
    have ha : a t = (ρ/6) • testState ψ := by
      change (6:ℝ)⁻¹ • y t = _
      rw [ht,smul_smul]
      congr 1
      ring
    change orderedValue hL (a t) j ≤ _
    rw [ha,← free]
    convert shift (ρ/6) (by positivity) using 1
    ring
  have iff := thresholdIff hT.le he hb hd
  refine ⟨fun h0 h1 => ?_,fun h0 h1 => ?_,?_⟩
  · have eq := iff.mp (atZero T h1)
    have le := atBump 0 h0
    linarith [mul_pos (by positivity : 0 < δ/6) hρ]
  · have eq := iff.mpr (atZero 0 h0)
    have le := atBump T h1
    linarith [mul_pos (by positivity : 0 < δ/6) hρ]
  intro M hm hM h0
  have ybound (t : ℝ) (ht : t ∈ Icc 0 T) : ‖y t‖ ≤ M := hm.2 ⟨t,ht,rfl⟩
  have abound (t : ℝ) : ‖a t‖ ≤ ‖y t‖ := by
    simp only [a,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (by norm_num : (0:ℝ)<6)]
    linarith [norm_nonneg (y t)]
  have ha (t : ℝ) (ht : t ∈ Icc 0 T) : ‖a t‖ ≤ 1 := (abound t).trans ((ybound t ht).trans hM)
  have fl : ∀ t ∈ Icc 0 T, -(F*M) ≤ B t := by
    intro t ht
    have hh : |B t| ≤ F*M := (hflux (a t) (ha t ht)).trans
      (mul_le_mul_of_nonneg_left ((abound t).trans (ybound t ht)) hF.le)
    exact (abs_le.mp hh).1
  have tmem : T ∈ Icc 0 T := ⟨hT.le,le_rfl⟩
  have endLip := lip (a T) 0 (ha T tmem) (by simp)
  rw [free,sub_zero] at endLip
  have fi : |e T-1/4| ≤ (K+1)*‖y T‖ :=
    endLip.trans (mul_le_mul (by linarith) (abound T) (norm_nonneg _) (by positivity))
  exact terminalStateNormFromSpectralEstimates hT.le (by positivity : 0<K+1) he hb hd fl (atBump 0 h0) fi

end KdVFull.Static
