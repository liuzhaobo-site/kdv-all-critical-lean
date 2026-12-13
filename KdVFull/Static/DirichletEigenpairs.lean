module

public import KdVFull.Static.DirichletGraph
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section
noncomputable section
open KdV Set MeasureTheory
open scoped RealInnerProductSpace
namespace KdVFull.Static

theorem differentialEigenpair_weak {L : ℝ} (hL : 0 < L) {a u : IntervalL2 L} {ell : ℝ}
    (hu : dirichletOperatorGraph hL.le a u (ell • u)) :
    ∃ d : FormDomain hL.le, formState hL.le d = u ∧ ∀ v : FormDomain hL.le,
      ⟪d,v⟫ - ⟪potentialTimesState hL.le a d,formState hL.le v⟫ =
        ell * ⟪u,formState hL.le v⟫ := by
  obtain ⟨d,q,hd,hq,hf⟩ := hu
  refine ⟨d,hd,?_⟩
  intro v
  have H := congrArg (fun z : IntervalL2 L => ⟪z,formState hL.le v⟫) hf
  simp only [real_inner_smul_left,inner_sub_left,inner_neg_left] at H
  change ⟪d.val,v.val⟫ - _ = _
  rw [dirichletWeakGreen hL _ _ hq]
  exact H.symm

/-- Two-potential identity for actual H² Dirichlet eigenpairs. No continuity
of the eigenfunction choices is needed for this subtraction identity. -/
theorem eigenvalueTwoPotentialIdentity {L : ℝ} (hL : 0 < L) {a b u v : IntervalL2 L} {ell k : ℝ}
    (hu : dirichletOperatorGraph hL.le a u (ell • u))
    (hv : dirichletOperatorGraph hL.le b v (k • v)) :
    (ell-k)*⟪u,v⟫ = -(∫ x, (a x-b x)*u x*v x ∂intervalMeasure L) := by
  obtain ⟨d,hd,h1⟩ := differentialEigenpair_weak hL hu
  obtain ⟨e,he,h2⟩ := differentialEigenpair_weak hL hv
  have h1' := h1 e
  have h2' := h2 d
  rw [he] at h1'
  rw [hd,real_inner_comm d e,real_inner_comm u v] at h2'
  let A := potentialTimesState hL.le a d
  let B := potentialTimesState hL.le b e
  have hh : (∫ x, (a x-b x)*u x*v x ∂intervalMeasure L) = ⟪A,v⟫ - ⟪B,u⟫ := by
    rw [L2.inner_def,L2.inner_def,← integral_sub (L2.integrable_inner (𝕜 := ℝ) A v)
      (L2.integrable_inner (𝕜 := ℝ) B u)]
    apply integral_congr_ae
    filter_upwards [potentialTimesState_ae hL.le a d,potentialTimesState_ae hL.le b e] with x ha hb
    change A x = _ at ha
    change B x = _ at hb
    rw [hd] at ha
    rw [he] at hb
    simp only [Real.inner_apply,ha,hb]
    ring
  rw [hh,sub_mul]
  change ⟪d,e⟫ - ⟪A,v⟫ = _ at h1'
  change ⟪d,e⟫ - ⟪B,u⟫ = _ at h2'
  linarith

theorem dirichletResolvent_infiniteEigenvalues {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) :
    Set.Infinite {μ : ℝ | Module.End.HasEigenvalue (dirichletResolvent hL.le a).toLinearMap μ} := by
  let R := (dirichletResolvent hL.le a).toLinearMap
  let S := {μ : ℝ | Module.End.HasEigenvalue R μ}
  intro hfin
  have : Finite S := hfin.to_subtype
  let V (μ : S) := Module.End.eigenspace R μ.val
  have (μ : S) : FiniteDimensional ℝ (V μ) := dirichletResolvent_finiteEigenspaces hL.le a
    (dirichletResolvent_eigenvalue_pos hL.le a μ.property).ne'
  let P : Submodule ℝ (IntervalL2 L) := ⨆ μ : S, V μ
  have : FiniteDimensional ℝ P := Submodule.finiteDimensional_iSup V
  have hP : P = ⨆ μ : ℝ, Module.End.eigenspace R μ := by
    apply le_antisymm (iSup_le (fun μ : S => le_iSup _ μ.val))
    refine iSup_le (fun μ => ?_)
    by_cases hμ : μ ∈ S
    · exact le_iSup V ⟨μ,hμ⟩
    · have he : Module.End.eigenspace R μ = ⊥ :=
        not_not.mp (fun h => hμ (Module.End.hasEigenvalue_iff.mpr h))
      rw [he]
      exact bot_le
  have htop : P = ⊤ := Submodule.orthogonal_eq_bot_iff.mp
    (by rw [hP]; exact dirichletResolvent_eigenspaces_total hL.le a)
  have : FiniteDimensional ℝ (IntervalL2 L) := Module.Finite.of_surjective P.subtype
    (fun x => ⟨⟨x,by rw [htop]; trivial⟩,rfl⟩)
  have : Finite ℕ := (((Polynomial.basisMonomials ℝ).linearIndependent.map' (polyLp L)
    (LinearMap.ker_eq_bot.mpr (polyLp_injective hL)))).finite
  exact _root_.not_finite ℕ

/-- Infinitely many distinct real eigenvalues occur in the actual Dirichlet
differential graph, for every L² potential and every L>0. -/
theorem dirichletOperator_infiniteEigenvalues {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) :
    Set.Infinite {ell : ℝ | ∃ u : IntervalL2 L, u ≠ 0 ∧ dirichletOperatorGraph hL.le a u (ell • u)} := by
  let F := fun μ : ℝ => μ⁻¹-dirichletShift a
  have hin : Function.Injective F := by
    intro x y h
    exact inv_injective (sub_left_inj.mp h)
  apply ((dirichletResolvent_infiniteEigenvalues hL a).image hin.injOn).mono
  rintro _ ⟨μ,hμ,rfl⟩
  have h0 := (dirichletResolvent_eigenvalue_pos hL.le a hμ).ne'
  obtain ⟨u,hu,hu0⟩ := hμ.exists_hasEigenvector
  have hR : dirichletResolvent hL.le a u = μ • u := Module.End.mem_eigenspace_iff.mp hu
  refine ⟨u,hu0,(dirichletEigen_iff hL a u hu0 _).mpr ?_⟩
  simpa only [F,sub_add_cancel,inv_inv,ne_eq,inv_eq_zero] using And.intro h0 hR

end KdVFull.Static
