module
public import KdVFull.Static.DirichletDivergence
public import KdVFull.Static.DualRate

@[expose] public section
noncomputable section
open KdV Set MeasureTheory
open scoped RealInnerProductSpace
namespace KdVFull.Static

private theorem profileTop_eq_primitive {L : ℝ} (hL : 0≤L) (q : IntervalL2 L) :
    ⇑(profileTop hL (primitiveProfileCLM hL q)) =ᵐ[intervalMeasure L] ⇑(primitiveCLM hL q) :=
  (profileTopMem hL (primitiveProfileCLM hL q)).coeFn_toLp.trans (profileToLp_ae hL _).symm

private theorem gradientPair_eq {L : ℝ} (hL : 0≤L) (g : SpatialL1 L) (q : IntervalL2 L) :
    gradientPair hL g q = ∫ x, g x*primitiveCLM hL q x ∂intervalMeasure L := by
  change mulForm.lpPairing _ 1 ⊤ _ (profileTop hL (primitiveProfileCLM hL q)) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [profileTop_eq_primitive hL q] with x hx
  exact congrArg (g x * ·) hx

/-- The L¹ pairing with the spatial derivative of the squared eigenfunction. -/
def dirichletSourceFlux {L : ℝ} (hL : 0<L) (a : IntervalL2 L) (G : SpatialL1 L) (j : ℕ) : ℝ :=
  gradientPair hL.le G (orderedProductSecond hL j a a)

theorem dirichletSourceFlux_integral {L : ℝ} (hL : 0<L) (a : IntervalL2 L)
    (G : SpatialL1 L) (j : ℕ) (P : DirichletEigenProfile a (orderedState hL a j) (orderedValue hL a j)) :
    dirichletSourceFlux hL a G j = ∫ x, G x*deriv (fun z => P.value z^2) x ∂intervalMeasure L := by
  unfold dirichletSourceFlux
  rw [gradientPair_eq]
  apply integral_congr_ae
  filter_upwards [(orderedProduct_primitives hL j a a P P).2.1] with x hx
  rw [hx]
  change _ = G x * deriv (P.value^2) x
  rw [((P.derivative x).pow 2).deriv]
  ring

theorem dirichletSourceFlux_continuous {L : ℝ} (hL : 0<L) (j : ℕ) :
    Continuous (fun p : IntervalL2 L × SpatialL1 L => dirichletSourceFlux hL p.1 p.2 j) := by
  let diag := fun p : IntervalL2 L × SpatialL1 L => (p.1,p.1)
  have dc : Continuous diag := continuous_fst.prodMk continuous_fst
  have cq := (orderedProductSecond_continuous hL j).comp dc
  have cg : Continuous (fun p : IntervalL2 L × SpatialL1 L => gradientPair hL.le p.2) :=
    (gradientPair hL.le).continuous.comp continuous_snd
  apply cg.clm_apply
  change Continuous ((fun p : IntervalL2 L × IntervalL2 L => orderedProductSecond hL j p.1 p.2) ∘ diag)
  exact cq

theorem dirichletSourceFlux_zero {L : ℝ} (hL : 0<L) (a : IntervalL2 L) (j : ℕ) :
    dirichletSourceFlux hL a 0 j = 0 := by simp [dirichletSourceFlux]

theorem dirichletRate_physical {L : ℝ} (hL : 0<L) (j : ℕ) {a p : IntervalL2 L}
    (G : SpatialL1 L) (hs : DirichletSlice L a p) :
    -(potentialRate hL.le 3 a p G (orderedProductSecond hL j a a)) =
      (4*orderedValue hL a j-1)*dirichletFluxCoefficient hL a j + dirichletSourceFlux hL a G j := by
  let e := orderedValue hL a j
  let q := orderedProductSecond hL j a a
  let v := primitiveCLM hL.le q
  obtain ⟨P,_⟩ := (orderedState_spec hL a j).2.2
  have vi : ⟪a,v⟫ = ∫ x, a x*v x ∂intervalMeasure L := by
    rw [real_inner_comm]
    exact intervalInner_eq v a (ae_eq_refl _)
  have vflux : ⟪a,v⟫ = dirichletFluxCoefficient hL a j := by
    rw [vi,dirichletFlux_integral hL a j P]
    apply integral_congr_ae
    filter_upwards [(orderedProduct_primitives hL j a a P P).2.1] with x hx
    change v x = _ at hx
    rw [hx]
    change _ = a x * deriv (P.value^2) x
    rw [((P.derivative x).pow 2).deriv]
    ring
  have qi : ⟪p,q⟫ = ∫ x, p x*q x ∂intervalMeasure L := by
    rw [real_inner_comm]
    exact intervalInner_eq q p (ae_eq_refl _)
  have si : gradientPair hL.le (squareL1 a) q = ∫ x, (a x)^2*v x ∂intervalMeasure L := by
    rw [gradientPair_eq]
    exact integral_congr_ae ((squareL1_ae a).mono (fun x hx => congrArg (· * v x) hx))
  have mv : MemLp (⇑v) ⊤ (intervalMeasure L) :=
    (memLp_congr_ae (profileTop_eq_primitive hL.le q)).mp (Lp.memLp _)
  have ia : Integrable (fun x => a x*v x) (intervalMeasure L) := (Lp.memLp a).integrable_mul (Lp.memLp v)
  have iq : Integrable (fun x => p x*q x) (intervalMeasure L) := (Lp.memLp p).integrable_mul (Lp.memLp q)
  have isq : Integrable (fun x => (a x)^2*v x) (intervalMeasure L) :=
    ((memLp_congr_ae (squareL1_ae a)).mp (Lp.memLp (squareL1 a))).integrable_mul mv
  have d := dirichletFluxDivergence hL j hs
  have comb : (∫ x, p x*q x-(3*((a x)^2*v x)+(4*e)*(a x*v x)) ∂intervalMeasure L) = 0 := by
    convert d using 1
    apply integral_congr_ae (.of_forall (fun x => ?_))
    ring
  have isum : Integrable (fun x => 3*((a x)^2*v x)+(4*e)*(a x*v x)) (intervalMeasure L) :=
    (isq.const_mul 3).add (ia.const_mul (4*e))
  rw [integral_sub iq isum,
    integral_add (isq.const_mul 3) (ia.const_mul (4*e)),integral_const_mul,integral_const_mul,
    ←si,←vi,←qi] at comb
  change -(⟪a,v⟫+gradientPair hL.le ((3:ℝ) • squareL1 a-G) q-⟪p,q⟫) =
    (4*e-1)*dirichletFluxCoefficient hL a j+gradientPair hL.le G q
  rw [←vflux,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
  linarith

end KdVFull.Static
