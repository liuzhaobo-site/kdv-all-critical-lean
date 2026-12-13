module
public import KdVFull.Spectrum.ReturnSpatialSlices
public import KdVFull.Spectrum.ObservationSmoothReturn
public import KdVFull.Literature.LargeTimeFlatProfile
public import KdV.Lift.Extension

@[expose] public section
noncomputable section
open Set KdV MeasureTheory KdVFull.Literature.LargeTime
namespace KdVFull.Spectrum

/-- The physical compact Airy jet represents the prescribed L² state and
attains the given boundary control at every order of time differentiation. -/
theorem ReturnGraphJet.compactAiryJet {L T : ℝ} (J : ReturnGraphJet L T) (hL : 0<L) :
    ∃ Y : CompactAiryJet L T, (∀ n t, ⇑(J.z n t) =ᵐ[intervalMeasure L] (Y.Y n).val t) ∧
      ∀ n t, (Y.Y n).dx t L=J.g n t := by
  obtain ⟨S⟩ := J.spatialSlices hL
  let D := fun n t x => -S.u (n+1) t x-S.p n t x
  have cd (n) : Continuous (Function.uncurry (D n)) := (S.cu (n+1)).neg.sub (S.cp n)
  let V := fun n t => Lift.tangentExtend hL.le (S.u n t) (S.p n t)
  let X := fun n t => Lift.tangentExtend hL.le (S.p n t) (S.q n t)
  let XX := fun n t => Lift.tangentExtend hL.le (S.q n t) (D n t)
  have cv (n) : Continuous (Function.uncurry (V n)) := Lift.tangentExtend_joint _ _ _ (S.cu n) (S.cp n)
  have cx (n) : Continuous (Function.uncurry (X n)) := Lift.tangentExtend_joint _ _ _ (S.cp n) (S.cq n)
  have cxx (n) : Continuous (Function.uncurry (XX n)) := Lift.tangentExtend_joint _ _ _ (S.cq n) (cd n)
  have ev (n t x) (hx : x∈Icc 0 L) : V n t x=S.u n t x := Lift.tangentExtend_eq _ _ _ hx
  have ex (n t x) (hx : x∈Icc 0 L) : X n t x=S.p n t x := Lift.tangentExtend_eq _ _ _ hx
  have exx (n t x) (hx : x∈Icc 0 L) : XX n t x=S.q n t x := Lift.tangentExtend_eq _ _ _ hx
  have time {F H : ℕ → ℝ → ℝ → ℝ} (d : ∀ n t x, HasDerivAt (fun s => H n s x) (H (n+1) t x) t)
      (e : ∀ n t x, x∈Icc 0 L → F n t x=H n t x) (n t x) (hx : x∈uIcc 0 L) :
      HasDerivAt (fun s => F n s x) (F (n+1) t x) t := by
    have hm : x∈Icc 0 L := uIcc_of_le hL.le ▸ hx
    simpa only [e _ _ x hm] using d n t x
  let Y (n : ℕ) : Moment.ClassicalField L := {
    val := V n
    dt := V (n+1)
    dx := X n
    dxx := XX n
    dxxx := D n
    time := time S.du ev n
    space := by
      intro t x hx
      rw [uIcc_of_le hL.le] at hx
      obtain ⟨d1,d2,d3⟩ := S.space n t x hx
      rw [ex n t x hx,exx n t x hx]
      exact ⟨Lift.tangentExtend_derivative hL _ _ hx d1,
        Lift.tangentExtend_derivative hL _ _ hx d2,Lift.tangentExtend_derivative hL _ _ hx d3⟩
    cont := cv n
    contT := cv (n+1)
    contX := fun t => (cx n).comp (f:=fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id)
    contXXX := fun t => (cd n).comp (f:=fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id) }
  have Yrep (n t) : ⇑(J.z n t) =ᵐ[intervalMeasure L] (Y n).val t := by
    filter_upwards [S.rep n t,ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hr hx
    exact hr.trans (ev _ _ _ (Ioo_subset_Icc_self hx)).symm
  have zeroOn (n t) (h : J.z n t=0) : EqOn (S.u n t) 0 (Icc 0 L) := by
    have hrep := S.rep n t
    rw [h] at hrep
    exact interval_trace_unique hL (hrep.symm.trans (Lp.coeFn_zero ℝ 2 _))
      (((S.cu n).comp (f := fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id)).continuousOn) continuousOn_const
  refine ⟨⟨Y,fun _ _ _ _ => rfl,time S.dp ex,time S.dq exx,cx,cxx,?_,?_,?_,?_⟩,Yrep,?_⟩
  · intro n t x hx
    rw [uIcc_of_le hL.le] at hx
    change V (n+1) t x + X n t x + D n t x = 0
    rw [ev _ _ _ hx,ex _ _ _ hx]
    dsimp only [D]
    ring
  · intro n t
    simpa only [Y,ev n t 0 (left_mem_Icc.mpr hL.le),ev n t L (right_mem_Icc.mpr hL.le)] using (S.traces n t).imp_right And.left
  · intro n t ht x hx
    obtain ⟨ε,he,quiet⟩ := J.collar
    have z := (quiet n t (ht.imp (fun h => h.trans he.le) (fun h => by linarith))).1
    rw [uIcc_of_le hL.le] at hx
    exact (ev n t x hx).trans (zeroOn n t z hx)
  · obtain ⟨t,ht,nz⟩ := J.nonzero
    refine ⟨t,Ioo_subset_Icc_self ht,?_⟩
    by_contra! h
    apply nz
    apply Lp.ext
    filter_upwards [Yrep 0 t,Lp.coeFn_zero ℝ 2 (intervalMeasure L),
      ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x a b hx
    exact a.trans ((h x (Ioo_subset_Icc_self hx)).trans b.symm)
  · intro n t
    exact (ex n t L (right_mem_Icc.mpr hL.le)).trans (S.traces n t).2.2

theorem compactAiryJet_exists {L T : ℝ} (hL : 0<L) (hT : 0<T) : Nonempty (CompactAiryJet L T) := by
  obtain ⟨J⟩ := smooth_return_graph hL hT
  obtain ⟨Y,_,_⟩ := J.compactAiryJet hL
  exact ⟨Y⟩

end KdVFull.Spectrum
