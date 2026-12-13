module
public import KdVFull.Spectrum.UnobservableNoncritical
public import KdVFull.Endpoints.NonunitClassification

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1500000
open Set KdV
open scoped RealInnerProductSpace
namespace KdVFull.Spectrum

theorem terminal_right_inverse {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (ha : Function.Surjective (terminalControl hL hT)) :
    ∃ J : IntervalL2 L →L[ℝ] IntervalL2 T, ∀ z, terminalControl hL hT (J z)=z := by
  let A := terminalControl hL hT
  let W := A.kerᗮ
  let : CompleteSpace A.ker := A.isClosed_ker.isComplete.completeSpace_coe
  let : CompleteSpace W := A.ker.isClosed_orthogonal.isComplete.completeSpace_coe
  let D := A.comp W.subtypeL
  have inj : D.ker=⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    have z : w.val ∈ A.ker := hw
    exact Subtype.ext (inner_self_eq_zero.mp (A.ker.inner_right_of_mem_orthogonal z w.property))
  have sur : D.range=⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro z
    obtain ⟨v,hv⟩ := ha z
    refine ⟨⟨v-A.ker.starProjection v,A.ker.sub_starProjection_mem_orthogonal v⟩,?_⟩
    change A (v-A.ker.starProjection v)=z
    rw [map_sub,show A (A.ker.starProjection v)=0 from (A.ker.orthogonalProjectionOnto v).property,sub_zero]
    exact hv
  let E := ContinuousLinearEquiv.ofBijective D inj sur
  exact ⟨W.subtypeL.comp E.symm.toContinuousLinearMap,fun z => E.apply_symm_apply z⟩

/-- Local nonlinear exact controllability, with a control of arbitrarily
prescribed small norm, in the original Nguyen weak-solution relation. -/
theorem noncritical_nonlinear_exact {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hn : ∀ k l : ℕ, 0<k → 0<l → L≠KdV.Spectrum.length k l) :
    Endpoints.exactSumBall (Endpoints.nguyenReach L T) := by
  obtain ⟨J,hJ⟩ := terminal_right_inverse hL hT (noncritical_exact_controllability hL hT hn)
  let F := observationResponse hL hT
  let X := IntervalL2 L
  let U := IntervalL2 T
  let Y := EnergyBanach hL.le hT.le
  let V := Y × U
  let E := evalEnergy hL.le hT.le ⟨T,hT.le,le_rfl⟩
  let I := F.data.comp (ContinuousLinearMap.inl ℝ X U)
  let C := F.data.comp (ContinuousLinearMap.inr ℝ X U)
  have right (z : X) : E (C (J z))=z := hJ z
  let I₀ := I.comp (ContinuousLinearMap.fst ℝ X X)
  let u₀ := J.comp ((ContinuousLinearMap.snd ℝ X X)-E.comp I₀)
  let H := (I₀+C.comp u₀).prod u₀
  let K := ((ContinuousLinearMap.id ℝ Y)-C.comp (J.comp E)).prod (-(J.comp E))
  let π := ContinuousLinearMap.fst ℝ Y U
  let B : V →L[ℝ] V →L[ℝ] V := ((K.postcomp Y).comp F.duhamel).bilinearComp π π
  intro η hη
  let R := min (η/2) (1/(4*(‖B‖+1)))
  have hR : 0<R := lt_min (half_pos hη) (by positivity)
  have hηr : R<η := (min_le_left ..).trans_lt (half_lt_self hη)
  have bound : ‖B‖*R ≤ 1/4 := by
    have h : R ≤ 1/(4*(‖B‖+1)) := min_le_right .. 
    have m := (le_div_iff₀ (by positivity : 0<4*(‖B‖+1))).mp h
    nlinarith
  let δ := R/(2*(‖H‖+1))
  have hd : 0<δ := div_pos hR (by positivity)
  refine ⟨δ,hd,?_⟩
  intro x z small
  have ns : ‖(x,z)‖ < δ := by
    rw [Prod.norm_def]
    exact max_lt (by linarith [norm_nonneg z]) (by linarith [norm_nonneg x])
  have data : ‖H (x,z)‖ ≤ R/2 := by
    have m := (lt_div_iff₀ (by positivity : 0<2*(‖H‖+1))).mp ns
    nlinarith only [m,H.le_opNorm (x,z),norm_nonneg (x,z)]
  obtain ⟨w,hw,eq⟩ := exists_quadratic_solution B (H (x,z)) hR.le data bound
  let y := w.1
  let u := w.2
  let q := F.duhamel y y
  let v := J (z-E (I x))
  let a := J (E q)
  have first := congrArg Prod.fst eq
  have second := congrArg Prod.snd eq
  change I x+C v+(q-C a)=y at first
  change v+(-a)=u at second
  have mild : y=F.data (x,u)+F.duhamel y y := by
    have sep : (x,u)=(x,(0:U)) + ((0:X),u) := by simp
    have ed : F.data (x,u)=I x+C u := (congrArg F.data sep).trans (F.data.map_add ..)
    refine Eq.trans ?_ (congrArg (fun e : Y => e+q) ed.symm)
    have cs : C u=C v-C a := by
      calc
        C u = C (v+(-a)) := congrArg C second.symm
        _ = C v-C a := by rw [map_add,map_neg,sub_eq_add_neg]
    calc
      y = I x+C v+(q-C a) := first.symm
      _ = I x+(C v-C a)+q := by abel
      _ = I x+C u+q := by rw [cs]
  have final : E y=z := by
    calc
      E y = E (I x+C v+(q-C a)) := congrArg E first.symm
      _ = E (I x)+(z-E (I x))+(E q-E q) := by
        simp only [map_add,map_sub,v,a,right]
      _ = z := by abel
  refine ⟨u,(show ‖u‖ ≤ ‖w‖ from le_max_right _ _).trans_lt (hw.trans_lt hηr),energyCurve y,
    (F.energy_of_mild mild).nguyen hL,?_⟩
  change y.val.1 (projIcc 0 T hT.le T)=z
  rw [projIcc_of_mem hT.le (right_mem_Icc.mpr hT.le)]
  exact final

end KdVFull.Spectrum
