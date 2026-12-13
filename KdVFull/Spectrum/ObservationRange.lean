module
public import KdVFull.Spectrum.UnobservableFinite
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

@[expose] public section
noncomputable section
open Set KdV
open scoped RealInnerProductSpace
namespace KdVFull.Spectrum

/-- On the orthogonal complement of the invisible states the actual
control Gramian is invertible by the compact Fredholm alternative. -/
theorem terminal_range_exact {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    (terminalControl hL hT).range=(unreachable hL.le hT.le)ᗮ := by
  rw [unreachable_eq_observation_kernel hL hT]
  let A := terminalControl hL hT
  let B := boundaryObservation hL hT
  let W := B.kerᗮ
  have memW (v : IntervalL2 T) : A v ∈ W := by
    apply (B.ker.mem_orthogonal' _).mpr
    intro x hx
    rw [show ⟪A v,x⟫=⟪v,B x⟫ from terminal_duality hL hT v x,show B x=0 from hx,inner_zero_right]
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact memW v
  let : CompleteSpace W := B.ker.isClosed_orthogonal.isComplete.completeSpace_coe
  let P := A.codRestrict W memW
  let U := (adjointRemainder hL hT).comp W.subtypeL
  let G := U.adjoint.comp U
  have hc : IsCompactOperator G := ((adjointRemainder_compact hL hT).comp_clm W.subtypeL).clm_comp U.adjoint
  have adj (x : W) : P.adjoint x=B x.val := by
    apply ext_inner_left ℝ
    intro u
    rw [P.adjoint_inner_right,←show ⟪A u,x.val⟫=⟪u,B x.val⟫ from terminal_duality hL hT u x.val]
    rfl
  have gr : P.comp P.adjoint=1-G := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    change ⟪P (P.adjoint x),y⟫=⟪x-U.adjoint (U x),y⟫
    rw [adj,inner_sub_left,U.adjoint_inner_left]
    have H := congrArg (fun m : IntervalL2 L →L[ℝ] IntervalL2 L => m x.val) (control_gramian hL hT)
    change A (B x.val)=x.val-(adjointRemainder hL hT).adjoint (adjointRemainder hL hT x.val) at H
    change ⟪A (B x.val),y.val⟫=⟪x.val,y.val⟫-⟪adjointRemainder hL hT x.val,adjointRemainder hL hT y.val⟫
    rw [H,inner_sub_left,(adjointRemainder hL hT).adjoint_inner_left]
  have trivial (x : W) (hx : P.adjoint x=0) : x=0 := by
    have z : x.val ∈ B.ker := (adj x).symm.trans hx
    exact Subtype.ext (inner_self_eq_zero.mp (B.ker.inner_right_of_mem_orthogonal z x.property))
  have hn : ¬Module.End.HasEigenvalue G.toLinearMap 1 := by
    intro he
    obtain ⟨x,m,hx⟩ := he.exists_hasEigenvector
    have g : G x=x := by simpa using Module.End.mem_eigenspace_iff.mp m
    have eq := congrArg (fun r : W →L[ℝ] W => r x) gr
    change P (P.adjoint x)=x-G x at eq
    rw [g,sub_self] at eq
    apply hx
    apply trivial
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [P.adjoint_inner_left,eq,inner_zero_right]
  have res := (hc.hasEigenvalue_or_mem_resolventSet (μ := (1:ℝ)) one_ne_zero).resolve_left hn
  rw [spectrum.mem_resolventSet_iff,ContinuousLinearMap.isUnit_iff_bijective] at res
  intro y hy
  obtain ⟨w,hw⟩ := res.surjective (⟨y,hy⟩ : W)
  refine ⟨P.adjoint w,?_⟩
  have h := congrArg (fun r : W →L[ℝ] W => r w) gr
  change P (P.adjoint w)=(1-G) w at h
  have e : P (P.adjoint w)=(⟨y,hy⟩ : W) := h.trans (by simpa using hw)
  exact congrArg Subtype.val e

theorem reachable_isClosed {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    IsClosed (linearReachable hL.le hT.le) := by
  rw [reachable_range hL hT,terminal_range_exact hL hT]
  exact Submodule.isClosed_orthogonal _

theorem exact_controllability_iff {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    Function.Surjective (terminalControl hL hT) ↔ unreachable hL.le hT.le=⊥ := by
  change Function.Surjective (terminalControl hL hT).toLinearMap ↔ _
  rw [←LinearMap.range_eq_top]
  rw [terminal_range_exact hL hT,Submodule.orthogonal_eq_top_iff]

end KdVFull.Spectrum
