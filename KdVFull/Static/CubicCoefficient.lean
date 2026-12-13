module
public import KdVFull.Static.CubicIntegralLimit
public import KdVFull.Static.CubicFreeMode

@[expose] public section
noncomputable section
open KdV Set MeasureTheory
namespace KdVFull.Static

set_option maxHeartbeats 1200000 in
/-- Cubic comparison in §3.2. The hypotheses are the two original conservative
equations α_t+α_x+α_xxx=0 and β_t+β_x+β_xxx=−∂x(α²/2), the four zero time
endpoints, and membership in the KdV energy space. The right Neumann inputs
are arbitrary. -/
theorem cubic_coefficient_zero (n : ℕ) (hn : 0<n) {L T : ℝ} (len : L=2*Real.pi*n) (hT : 0<T)
    {α β : ℝ → IntervalL2 L} (eα : EnergyTrajectory L T α) (eβ : EnergyTrajectory L T β)
    (kα : DistributionLaw L T 0 α 0)
    (kβ : DistributionLaw L T 0 β (fun t => -(1/2:ℝ) • squareL1 (α t)))
    (a0 : α 0 = 0) (at' : α T = 0) (b0 : β 0 = 0) (bt : β T = 0) :
    (∫ t, ∫ x, α t x*β t x*Real.sin x ∂intervalMeasure L ∂intervalMeasure T) = 0 := by
  have hL : 0<L := by rw [len]; positivity
  let j := n-1
  let A := fun s t => cascadePotential s (α t) (β t)
  let F := fun s t => cascadeSource s (α t) (β t)
  let B := fun s t => dirichletFluxCoefficient hL (A s t) j
  let S := fun s t => dirichletSourceFlux hL (A s t) (F s t) j
  have ca := continuousOn_iff_continuous_domRestrict.mp eα.1
  have cb := continuousOn_iff_continuous_domRestrict.mp eβ.1
  have cA : Continuous (fun p : ℝ × Icc (0:ℝ) T => A p.1 p.2) :=
    ((continuous_fst.div_const 6).smul (ca.comp continuous_snd)).add
    (((continuous_fst.pow 2).div_const 6).smul (cb.comp continuous_snd))
  have ts : Continuous (Prod.snd : ℝ × Icc (0:ℝ) T → Icc (0:ℝ) T) := continuous_snd
  have cp := (productL1_continuous L).comp ((ca.comp ts).prodMk (cb.comp ts))
  have cF : Continuous (fun p : ℝ × Icc (0:ℝ) T => F p.1 p.2) :=
    (cp.const_smul (1/6:ℝ)).add ((continuous_fst.div_const 12).smul
      ((squareL1_continuous L).comp (cb.comp continuous_snd)))
  have cb' := (dirichletFlux_continuous hL j).comp cA
  have cs' := (dirichletSourceFlux_continuous hL j).comp (cA.prodMk cF)
  have bzero (t : ℝ) (_ : t ∈ Icc 0 T) : B 0 t = 0 := by simp [B,A,cascadePotential,dirichletFluxCoefficient]
  have critical : orderedValue hL 0 j = 1/4 := by subst L; exact orderedCriticalFree n hn hL
  have hm (s t : ℝ) : dirichletSourceFlux hL (A s t) (s^3 • F s t) j = s^3*S s t := by
    simp only [S,dirichletSourceFlux,map_smul,smul_apply,smul_eq_mul]
  have loops (s : ℝ) (hs : s≠0) : (∫ t in 0..T, Real.exp (-(4*∫ x in 0..t,B s x))*S s t) = 0 := by
    let G := fun t => s^3 • F s t
    have eg := cascade_energy hL.le hT.le eα eβ s
    have kg := cascade_distribution hL.le eα.1 eβ.1 kα kβ s
    have ci : Continuous (fun t : Icc (0:ℝ) T => (s,t)) := continuous_const.prodMk continuous_id
    have cf' := cF.comp ci
    have Fc : ContinuousOn (F s) (Icc 0 T) := continuousOn_iff_continuous_domRestrict.mpr cf'
    have gc : ContinuousOn G (Icc 0 T) := Fc.const_smul (s^3)
    have ce := (orderedValueContinuous hL j).comp_continuousOn eg.1
    have cf := (dirichletFlux_continuous hL j).comp_continuousOn eg.1
    have cg := (dirichletSourceFlux_continuous hL j).comp_continuousOn (eg.1.prodMk gc)
    have eq := forcedBalanceIntegral hT.le ce cf cg (fun t ht =>
      ((forcedDirichletBalance hL hT j eg kg gc).2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    change (∫ t in 0..T, Real.exp (-(4*∫ x in 0..t,B s x))*dirichletSourceFlux hL (A s t) (s^3 • F s t) j) =
      (orderedValue hL (A s T) j-1/4)*Real.exp (-(4*∫ x in 0..T,B s x))-(orderedValue hL (A s 0) j-1/4) at eq
    have e0 : A s 0 = 0 := by simp [A,cascadePotential,a0,b0]
    have eT : A s T = 0 := by simp [A,cascadePotential,at',bt]
    simp only [hm,eT,e0,critical,sub_self,zero_mul] at eq
    have mul : s^3*(∫ t in 0..T, Real.exp (-(4*∫ x in 0..t,B s x))*S s t) = 0 := by
      rw [← intervalIntegral.integral_const_mul]
      apply Eq.trans _ eq
      apply intervalIntegral.integral_congr
      intro t _
      ring
    exact (mul_eq_zero.mp mul).resolve_left (pow_ne_zero _ hs)
  have base := cubicIntegratingFactorLimit hT.le B S cb' cs' bzero loops
  have s0 (t : ℝ) : S 0 t = ((1/6:ℝ)*(1/L))*∫ x, α t x*β t x*Real.sin x ∂intervalMeasure L := by
    simp only [S,A,F,cascadePotential,cascadeSource,zero_div,zero_pow (by decide : 2≠0),zero_smul,add_zero,j]
    rw [criticalSourceFlux n hn len hL]
    change (1/L)*(∫ x, ((1/6:ℝ) • productL1 (α t) (β t) : SpatialL1 L) x*Real.sin x ∂intervalMeasure L) = _
    have ee : (∫ x, ((1/6:ℝ) • productL1 (α t) (β t) : SpatialL1 L) x*Real.sin x ∂intervalMeasure L) =
        (1/6:ℝ)*(∫ x, α t x*β t x*Real.sin x ∂intervalMeasure L) := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul (1/6:ℝ) (productL1 (α t) (β t)),productL1_ae (α t) (β t)] with x hx he
      rw [hx,Pi.smul_apply,smul_eq_mul,he]
      ring
    rw [ee]; ring
  simp_rw [s0] at base
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hT.le,integral_Ioc_eq_integral_Ioo] at base
  exact (mul_eq_zero.mp base).resolve_left (by positivity)

end KdVFull.Static
