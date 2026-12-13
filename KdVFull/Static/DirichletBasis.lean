module

public import KdVFull.Static.DirichletOrdering
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section
noncomputable section
open KdV Set MeasureTheory
open scoped RealInnerProductSpace
namespace KdVFull.Static

def orderedValue {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (j : ℕ) : ℝ :=
  (dirichletEigenvalueOrder hL a j).val

theorem orderedValue_strictMono {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) :
    StrictMono (orderedValue hL a) := (dirichletEigenvalueOrder hL a).strictMono

def orderedState {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (j : ℕ) : IntervalL2 L :=
  (orderedEigenfunction hL a j).exists.choose

theorem orderedState_spec {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (j : ℕ) :
    let u := orderedState hL a j
    let ell := orderedValue hL a j
    dirichletOperatorGraph hL.le a u (ell • u) ∧ ‖u‖ = 1 ∧
      ∃ P : DirichletEigenProfile a u ell, 0 < deriv P.value 0 :=
  (orderedEigenfunction hL a j).exists.choose_spec

def orderedGradient {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (j : ℕ) : FormDomain hL.le :=
  (differentialEigenpair_weak hL (orderedState_spec hL a j).1).choose

theorem orderedGradient_spec {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (j : ℕ) :
    let d := orderedGradient hL a j
    let u := orderedState hL a j
    formState hL.le d = u ∧ ∀ v : FormDomain hL.le, shiftedBilinear hL.le a d v =
      (orderedValue hL a j + dirichletShift a)*⟪u,formState hL.le v⟫ := by
  obtain ⟨hd,hh⟩ := (differentialEigenpair_weak hL (orderedState_spec hL a j).1).choose_spec
  refine ⟨hd,?_⟩
  intro v
  unfold orderedGradient
  rw [shiftedBilinear_apply,hh,hd,add_mul]

theorem orderedState_orthonormal {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) :
    Orthonormal ℝ (orderedState hL a) := by
  refine ⟨fun j => (orderedState_spec hL a j).2.1,?_⟩
  intro i j hij
  have h := eigenvalueTwoPotentialIdentity hL (orderedState_spec hL a i).1 (orderedState_spec hL a j).1
  simp only [sub_self,zero_mul,integral_zero,neg_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ((orderedValue_strictMono hL a).injective.ne hij))

/-- The ordered, oriented, normalized differential eigenfunctions form a
Hilbert basis of the actual real interval L² space. -/
def dirichletHilbertBasis {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) : HilbertBasis ℕ ℝ (IntervalL2 L) := by
  let R := dirichletResolvent hL.le a
  let P := Submodule.span ℝ (range (orderedState hL a))
  have heig (μ : ℝ) : Module.End.eigenspace R.toLinearMap μ ≤ P := by
    intro u hu
    by_cases hz : u = 0
    · simp [hz]
    have hR : R u = μ • u := Module.End.mem_eigenspace_iff.mp hu
    have hmu : μ ≠ 0 := by
      intro hh
      rw [hh,zero_smul] at hR
      exact hz ((dirichletResolvent_injective hL.le a) (hR.trans (map_zero _).symm))
    let ell := μ⁻¹-dirichletShift a
    have hg : dirichletOperatorGraph hL.le a u (ell • u) := by
      apply (dirichletEigen_iff hL a u hz ell).mpr
      simpa only [ell,sub_add_cancel,inv_inv,ne_eq,inv_eq_zero] using And.intro hmu hR
    let e : dirichletEigenvalues hL a := ⟨ell,u,hz,hg⟩
    let j := (dirichletEigenvalueOrder hL a).symm e
    have hj : orderedValue hL a j = ell := congrArg Subtype.val ((dirichletEigenvalueOrder hL a).apply_symm_apply e)
    obtain ⟨hg',hn,_⟩ := orderedState_spec hL a j
    rw [hj] at hg'
    have hn' : orderedState hL a j ≠ 0 := by intro h; rw [h,norm_zero] at hn; exact zero_ne_one hn
    obtain ⟨c,hc⟩ := dirichletEigenfunctions_collinear hL a _ _ ell hn' hg' hg
    rw [hc]
    exact P.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)
  apply HilbertBasis.mk (orderedState_orthonormal hL a)
  have htop : (⨆ μ : ℝ, Module.End.eigenspace R.toLinearMap μ).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr (dirichletResolvent_eigenspaces_total hL.le a)
  rw [← htop]
  exact Submodule.topologicalClosure_mono (iSup_le heig)

@[simp] theorem dirichletHilbertBasis_apply {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (j : ℕ) :
    dirichletHilbertBasis hL a j = orderedState hL a j := by
  simp [dirichletHilbertBasis]

theorem orderedState_parseval {L : ℝ} (hL : 0 < L) (a u : IntervalL2 L) :
    HasSum (fun j => ⟪u,orderedState hL a j⟫^2) (‖u‖^2) := by
  convert (dirichletHilbertBasis hL a).hasSum_inner_mul_inner u u using 1
  · ext j
    simp only [dirichletHilbertBasis_apply,pow_two,real_inner_comm u (orderedState hL a j)]
  · exact (real_inner_self_eq_norm_sq _).symm

end KdVFull.Static
