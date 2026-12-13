module
public import KdVFull.Literature.LargeTimeExactCriterion
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1200000
open KdV
open scoped RealInnerProductSpace
namespace KdVFull.Literature.LargeTime

variable {X U M : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- Extend the minimal-norm control lift on the closed terminal range to a
bounded linear map defined on all terminal states. -/
theorem range_control_lift (D : U →L[ℝ] X) (W : X →L[ℝ] M) (ker : W.ker=D.range) :
    ∃ H : X →L[ℝ] U, ∀ x, W x=0 → D (H x)=x := by
  let V := D.kerᗮ
  let : CompleteSpace D.ker := D.isClosed_ker.isComplete.completeSpace_coe
  let : CompleteSpace V := D.ker.isClosed_orthogonal.isComplete.completeSpace_coe
  let : CompleteSpace W.ker := W.isClosed_ker.isComplete.completeSpace_coe
  let F := (D.comp V.subtypeL).codRestrict W.ker (fun u => ker ▸ ⟨u.val,rfl⟩)
  have inj : F.ker=⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    have z : w.val∈D.ker := congrArg Subtype.val (show F w=0 from hw)
    exact Subtype.ext (inner_self_eq_zero.mp (D.ker.inner_right_of_mem_orthogonal z w.property))
  have sur : F.range=⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    obtain ⟨u,eq⟩ := show y.val∈D.range from ker ▸ y.property
    refine ⟨⟨u-D.ker.starProjection u,D.ker.sub_starProjection_mem_orthogonal u⟩,Subtype.ext ?_⟩
    change D (u-D.ker.starProjection u)=y.val
    rw [map_sub,show D (D.ker.starProjection u)=0 from (D.ker.orthogonalProjectionOnto u).property,sub_zero]
    exact eq
  let e := ContinuousLinearEquiv.ofBijective F inj sur
  let H := V.subtypeL.comp (e.symm.toContinuousLinearMap.comp W.ker.orthogonalProjectionOnto)
  refine ⟨H,?_⟩
  intro x hx
  let v : W.ker := ⟨x,hx⟩
  have ex : W.ker.orthogonalProjectionOnto x=v :=
    W.ker.orthogonalProjectionOnto_mem_subspace_eq_self v
  have k := congrArg Subtype.val (e.apply_symm_apply v)
  change D (e.symm (W.ker.orthogonalProjectionOnto x)).val=x
  rwa [ex]

variable {L T : ℝ}

/-- Correct the reachable component of the reference quadratic endpoint and
of each of its variations. Only missing-mode projections enter the hypotheses. -/
theorem frame_of_modal_variations (hL : 0<L) (hT : 0<T)
    (W : IntervalL2 L →L[ℝ] M) (u : IntervalL2 T) (P : IntervalL2 L →L[ℝ] IntervalL2 T)
    (kernel : W.ker=((terminalEnergy hL hT).comp (boundaryResponse hL hT)).range)
    (ret : terminalEnergy hL hT (boundaryResponse hL hT u)=0)
    (retP : ∀ x, terminalEnergy hL hT (boundaryResponse hL hT (P x))=0)
    (base : let C := boundaryResponse hL hT
      W (terminalEnergy hL hT ((Spectrum.observationResponse hL hT).duhamel (C u) (C u)))=0)
    (var : ∀ x, let B := (Spectrum.observationResponse hL hT).duhamel
      let C := boundaryResponse hL hT
      W (terminalEnergy hL hT (B (C u) (C (P x))+B (C (P x)) (C u)))=W x) :
    Nonempty (SecondOrderControlFrame hL hT) := by
  let E := terminalEnergy hL hT
  let C := boundaryResponse hL hT
  let B := (Spectrum.observationResponse hL hT).duhamel
  let a := C u
  let A := C.comp P
  let d := E (B a a)
  let V := E.comp ((B a).comp A+(B.flip a).comp A)
  obtain ⟨H,hH⟩ := range_control_lift (E.comp C) W kernel
  let v := H (-d)
  let J := H.comp (ContinuousLinearMap.id ℝ _-V)
  have hb : E (C v) = -d := hH _ (by simp [d,show W (E (B a a))=0 from base])
  have hj (x) : E (C (J x))=x-V x := hH (x-V x) (by rw [map_sub,show W (V x)=W x from var x,sub_self])
  refine ⟨⟨u,v,P,J,ret,retP,?_,?_⟩⟩
  · change E (C v+B a a)=0
    rw [map_add,hb]
    exact neg_add_cancel d
  · intro x
    change E (C (J x)+B a (A x)+B (A x) a)=x
    rw [add_assoc,map_add,hj]
    exact sub_add_cancel x (V x)

end KdVFull.Literature.LargeTime
