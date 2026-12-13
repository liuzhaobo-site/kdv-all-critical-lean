module
public import KdVFull.Linear.Causality
public import KdVFull.Linear.ClassicalGenerators
public import KdV.Control.UnrestrictedProduct
public import KdV.Control.NguyenSolution

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open Set MeasureTheory KdV
namespace KdVFull.Linear

/-- Full-data, uniformly bounded causal linear responses on 0<T≤1. -/
def uniform_neumann {L : ℝ} (hL : 0 < L) : UniformLinearNeumann hL.le :=
  uniformNeumannOfGenerators hL (fun _ ht => classical_generators hL ht.1) (by
    intro T ht d Y Z _ hy _ hz
    apply energy_eq_of_profile_eq hL ht.1.le
    apply ContinuousMap.ext
    intro t
    have E := forced_curves_unique hL ht.1 ((Y.val.1.continuous.comp continuous_projIcc).continuousOn)
      ((Z.val.1.continuous.comp continuous_projIcc).continuousOn) hy hz t.property
    change Y.val.1 (projIcc 0 T ht.1.le (t:ℝ))=Z.val.1 (projIcc 0 T ht.1.le (t:ℝ)) at E
    simpa only [projIcc_of_mem ht.1.le t.property] using E)
    (fun _ ht F => response_causal (hL := hL) (hT := ht.1) F)

/-- The initial trace and both spatial Dirichlet traces follow from the
Nguyen test formulation on every positive interval length. -/
theorem nguyen_energy_iff {L T : ℝ} (hL : 0 < L) (ht : T ∈ Ioc 0 1)
    {d : NeumannData L T} {y : ℝ → IntervalL2 L} :
    NguyenSolution d y ↔ EnergySolution L T d.1 d.2 y := by
  refine ⟨?_,fun h => h.nguyen hL⟩
  rintro ⟨cy,hy,p,hp,hd,hw⟩
  exact nguyen_recover_traces hL ht.1 d cy hy hp hd hw (-(weakH1Product hL.le hy hp))
    ((weakIdentity_iff_forced_of_h1 hL d hy hp hd).mp hw) ((uniform_neumann hL).response T ht)
    (fun Y _ cv V => forced_curves_unique hL ht.1 cy cv Y V)

/-- The energy representative is uniformly bounded and represents every
Nguyen solution at every time of the closed cylinder. -/
theorem nguyen_choice {L T : ℝ} (hL : 0 < L) (ht : T ∈ Ioc 0 1) (d : NeumannData L T)
    (hd : ‖d‖ ≤ (uniform_neumann hL).radius) :
    let F := uniform_neumann hL
    let Y := F.choice ht d
    ‖Y‖ ≤ 2*F.dataBound*‖d‖ ∧ NguyenSolution d (flattenProfile ht.1.le Y.val.1) ∧
      ∀ y, NguyenSolution d y → EqOn y (flattenProfile ht.1.le Y.val.1) (Icc 0 T) := by
  let F := uniform_neumann hL
  have r := hd.trans (F.radius_le T ht)
  have h := F.choice_spec ht d r
  refine ⟨h.2.2.2.trans (by gcongr; exact F.data_le T ht),h.2.2.1.nguyen hL,?_⟩
  intro y hy
  exact (F.response T ht).unique_energy_solution (F.causal T ht) r ((nguyen_energy_iff hL ht).mp hy) h.2.2.1

/-- Lipschitz stability in the full energy norm for simultaneous changes
of initial state and Neumann control. -/
theorem choice_lipschitz {L T : ℝ} (hL : 0 < L) (ht : T ∈ Ioc 0 1) (d e : NeumannData L T)
    (hd : ‖d‖ ≤ (uniform_neumann hL).radius) (he : ‖e‖ ≤ (uniform_neumann hL).radius) :
    let F := uniform_neumann hL
    ‖F.choice ht d-F.choice ht e‖ ≤ 2*F.dataBound*‖d-e‖ := by
  let F := uniform_neumann hL
  have h := F.choice_spec ht d (hd.trans (F.radius_le T ht))
  have h' := F.choice_spec ht e (he.trans (F.radius_le T ht))
  exact ((F.response T ht).small_lipschitz (F.response T ht).radius_contracts h.2.1 h'.2.1 h.1 h'.1).trans
    (by gcongr; exact F.data_le T ht)

end KdVFull.Linear
