module
public import KdVFull.Spectrum.UnobservableInvariant
public import KdV.Operator.SingleValued

@[expose] public section
noncomputable section
open Set KdV MeasureTheory
open scoped RealInnerProductSpace
namespace KdVFull.Spectrum

local instance {L T : ℝ} (hL : 0 < L) (hT : 0 < T) : FiniteDimensional ℝ (conservativeStates hL hT) :=
  conservativeStates_finite hL hT

theorem conservative_projection_commutes {L T s : ℝ} (hL : 0 < L) (hT : 0 < T) (hs : 0 ≤ s)
    (x : IntervalL2 L) :
    (conservativeStates hL hT).starProjection (forward L hL s x)=
      forward L hL s ((conservativeStates hL hT).starProjection x) := by
  let W := conservativeStates hL hT
  let R := Linear.positiveFamily hL
  rcases hs.eq_or_lt with e|hp
  · subst s; simp [forward,(Linear.positiveFamily hL).homogeneous_zero hL]
  let S := R.solutionOperator hL hs
  let B := (boundaryObservation hL hp).comp (reflectState L).toContinuousLinearMap
  have cross (w : W) (z : IntervalL2 L) : ⟪S w.val,S z⟫=⟪w.val,z⟫ := by
    have zero : B w.val=0 := (conservativeStates_iff hL hp _).mpr (conservativeStates_permanent hL hT _ w.property hs)
    have all (v : IntervalL2 L) : ‖S v‖^2+‖B v‖^2=‖v‖^2 := observed_energy hL hp v
    have p := all (w.val+z)
    simp only [map_add,zero,zero_add,norm_add_sq_real] at p
    have e := all w.val
    rw [zero,norm_zero,zero_pow (by decide : 2≠0),add_zero] at e
    linarith only [p,e,all z]
  let D := (S.toLinearMap.comp W.subtype).codRestrict W (fun z => conservativeStates_invariant hL hT z.property hs)
  let : FiniteDimensional ℝ W := conservativeStates_finite hL hT
  have inj : Function.Injective D := by
    apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    intro y hy
    have eq : S y.val=0 := congrArg Subtype.val (show D y=0 from hy)
    have e := conservativeStates_permanent hL hT _ y.property hs
    change ‖S y.val‖=‖y.val‖ at e
    rw [eq,norm_zero] at e
    exact Subtype.ext (norm_eq_zero.mp e.symm)
  change W.starProjection (S x)=S (W.starProjection x)
  apply W.eq_starProjection_of_mem_orthogonal (conservativeStates_invariant hL hT (W.orthogonalProjectionOnto x).property hs)
  change S x-S (W.starProjection x) ∈ Wᗮ
  rw [←map_sub]
  apply (W.mem_orthogonal _).mpr
  intro w hw
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective inj (⟨w,hw⟩ : W)
  have he : S v.val=w := congrArg Subtype.val hv
  rw [←he,cross]
  exact W.inner_right_of_mem_orthogonal v.property (W.sub_starProjection_mem_orthogonal x)

private def generatorDomain {L T : ℝ} (hL : 0 < L) (hT : 0 < T) : Submodule ℝ (conservativeStates hL hT) where
  carrier := {x | ∃ f : conservativeStates hL hT, OperatorGraph L x.val f.val}
  zero_mem' := by
    refine ⟨0,?_⟩
    exact ((Linear.positiveFamily hL).graph zero_lt_one _ _).mpr (by simp)
  add_mem' := by
    rintro x y ⟨f,hf⟩ ⟨g,hg⟩
    exact ⟨f+g,by simpa using operatorGraph_combine hL hf hg 1 1⟩
  smul_mem' := by
    rintro c x ⟨f,hf⟩
    exact ⟨c • f,by simpa using operatorGraph_combine hL hf hf c 0⟩

theorem conservative_graph {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (x : conservativeStates hL hT) :
    ∃ f : conservativeStates hL hT, OperatorGraph L x.val f.val := by
  let W := conservativeStates hL hT
  let : FiniteDimensional ℝ W := conservativeStates_finite hL hT
  let P := W.orthogonalProjectionOnto
  let R := Linear.positiveFamily hL
  have hc := (generatorDomain hL hT).closed_of_finiteDimensional
  have all (z : IntervalL2 L) : P z ∈ generatorDomain hL hT := by
    apply closure_minimal (s := (smoothSubspace L : Set (IntervalL2 L))) _ (hc.preimage P.continuous) ((smoothControls_dense L) z)
    rintro y ⟨ψ,hy⟩
    have e : y=testState ψ := Lp.ext (hy.trans (smooth_memLp ψ).coeFn_toLp.symm)
    subst y
    let f := testState (testKdV ψ)
    refine ⟨P f,(R.generator_iff hL _ _).mpr ?_⟩
    have d := W.starProjection.hasFDerivAt.comp_hasDerivWithinAt 0 ((R.generator_iff hL (testState ψ) f).mp (test_in_operatorGraph ψ))
    rw [map_neg] at d
    apply d.congr_of_mem _ (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    intro s hs
    exact (conservative_projection_commutes hL hT hs.1 _).symm
  have h := all x.val
  rwa [show P x.val=x from W.orthogonalProjectionOnto_mem_subspace_eq_self x] at h

def conservativeGenerator {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    conservativeStates hL hT →ₗ[ℝ] conservativeStates hL hT where
  toFun x := (conservative_graph hL hT x).choose
  map_add' x y := Subtype.ext (operatorGraph_singleValued hL (conservative_graph hL hT (x+y)).choose_spec
    (by simpa using operatorGraph_combine hL (conservative_graph hL hT x).choose_spec (conservative_graph hL hT y).choose_spec 1 1))
  map_smul' c x := Subtype.ext (operatorGraph_singleValued hL (conservative_graph hL hT (c • x)).choose_spec
    (by simpa using operatorGraph_combine hL (conservative_graph hL hT x).choose_spec (conservative_graph hL hT x).choose_spec c 0))

theorem conservativeGenerator_graph {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (x : conservativeStates hL hT) :
    OperatorGraph L x.val (conservativeGenerator hL hT x).val := (conservative_graph hL hT x).choose_spec

end KdVFull.Spectrum
