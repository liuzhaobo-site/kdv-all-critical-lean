module
public import KdVFull.Spectrum.ObservationLoopJet
public import KdVFull.Linear.PositiveRegularity
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
noncomputable section
open Set KdV MeasureTheory
namespace KdVFull.Spectrum

/-- Spatial representatives of all time derivatives, including the supplied Neumann trace. -/
structure ReturnSpatialSlices {L T : ℝ} (J : ReturnGraphJet L T) where
  u : ℕ → ℝ → ℝ → ℝ
  p : ℕ → ℝ → ℝ → ℝ
  q : ℕ → ℝ → ℝ → ℝ
  cu : ∀ n, Continuous (Function.uncurry (u n))
  cp : ∀ n, Continuous (Function.uncurry (p n))
  cq : ∀ n, Continuous (Function.uncurry (q n))
  du : ∀ n t x, HasDerivAt (fun s => u n s x) (u (n+1) t x) t
  dp : ∀ n t x, HasDerivAt (fun s => p n s x) (p (n+1) t x) t
  dq : ∀ n t x, HasDerivAt (fun s => q n s x) (q (n+1) t x) t
  space : ∀ n t x, x∈Icc 0 L →
    HasDerivWithinAt (u n t) (p n t x) (Icc 0 L) x ∧
    HasDerivWithinAt (p n t) (q n t x) (Icc 0 L) x ∧
    HasDerivWithinAt (q n t) (-u (n+1) t x-p n t x) (Icc 0 L) x
  rep : ∀ n t, ⇑(J.z n t) =ᵐ[intervalMeasure L] u n t
  traces : ∀ n t, u n t 0=0 ∧ u n t L=0 ∧ p n t L=J.g n t

set_option maxHeartbeats 2500000 in
theorem ReturnGraphJet.spatialSlices {L T : ℝ} (J : ReturnGraphJet L T) (hL : 0<L) :
    Nonempty (ReturnSpatialSlices J) := by
  let R := Linear.positiveFamily hL
  let G := R.R 1
  obtain ⟨B⟩ := Linear.resolventDerivatives_exist hL G (fun f => (R.graph zero_lt_one _ _).mpr (by simp [G]))
  let v := fun n t => J.z n t-J.g n t • shapeState L
  let f := fun n t => -J.z (n+1) t-J.g n t • slopeState L
  let A := fun n t => v n t+f n t
  have dA (n t) : HasDerivAt (A n) (A (n+1) t) t :=
    ((J.dz n t).sub ((J.dg n t).smul_const _)).add (((J.dz (n+1) t).neg).sub ((J.dg n t).smul_const _))
  have ca (n) : Continuous (A n) := continuous_iff_continuousAt.mpr (fun t => (dA n t).continuousAt)
  have cg (n) : Continuous (J.g n) := continuous_iff_continuousAt.mpr (fun t => (J.dg n t).continuousAt)
  have e (n t) : v n t=G (A n t) := by simpa [G,A,v,f] using (R.graph zero_lt_one _ _).mp (J.graph n t)
  let F (a b : IntervalL2 L →L[ℝ] IntervalL2 L) := (sobolevProfile hL.le).comp (a.prod b)
  let H (W : IntervalL2 L →L[ℝ] OnSegment L ℝ) (n : ℕ) (t x : ℝ) :=
    flattenProfile hL.le (W (A n t)) x
  have contH (W n) : Continuous (Function.uncurry (H W n)) :=
    continuous_eval.comp (((W.continuous.comp (ca n)).comp continuous_fst).prodMk
      ((show Continuous (projIcc 0 L hL.le) from continuous_projIcc).comp continuous_snd))
  have timeH (W n t x) : HasDerivAt (fun s => H W n s x) (H W (n+1) t x) t :=
    ((ContinuousMap.evalCLM ℝ (projIcc 0 L hL.le x) (M:=ℝ)).comp W).hasFDerivAt.comp_hasDerivAt t (dA n t)
  let V := H (F G B.P)
  let P := H (F B.P B.Q)
  let Q := H (F B.Q B.D)
  let U := fun n t x => V n t x+J.g n t*neumannShape L x
  let X := fun n t x => P n t x+J.g n t*neumannSlope L x
  let XX := fun n t x => Q n t x+J.g n t*(2/L)
  have cs : Continuous (neumannShape L) := by unfold neumannShape; fun_prop
  have cp : Continuous (neumannSlope L) := by unfold neumannSlope; fun_prop
  have cu (n) : Continuous (Function.uncurry (U n)) :=
    (contH _ n).add (((cg n).comp continuous_fst).mul (cs.comp continuous_snd))
  have cx (n) : Continuous (Function.uncurry (X n)) :=
    (contH _ n).add (((cg n).comp continuous_fst).mul (cp.comp continuous_snd))
  have valAe (n t) : ⇑(v n t) =ᵐ[intervalMeasure L] V n t := e n t ▸ sobolevProfile_ae hL _ _ (B.first _)
  have slopeAe (n t) : ⇑(B.P (A n t)) =ᵐ[intervalMeasure L] P n t := sobolevProfile_ae hL _ _ (B.second _)
  have rep (n t) : ⇑(J.z n t) =ᵐ[intervalMeasure L] U n t := by
    filter_upwards [valAe n t,Lp.coeFn_sub (J.z n t) (J.g n t • shapeState L),
      Lp.coeFn_smul (J.g n t) (shapeState L),shapeState_ae L] with x hv hsub hm hs
    change (J.z n t-J.g n t • shapeState L) x = V n t x at hv
    change (J.z n t-J.g n t • shapeState L) x = J.z n t x-(J.g n t • shapeState L) x at hsub
    change (J.g n t • shapeState L) x = J.g n t*(shapeState L x) at hm
    change _ = V n t x + J.g n t*neumannShape L x
    rw [hsub,hm,hs] at hv
    linarith
  refine ⟨⟨U,X,XX,cu,cx,fun n => (contH _ n).add (((cg n).comp continuous_fst).mul continuous_const),
    fun n t x => (timeH _ n t x).add ((J.dg n t).mul_const _),
    fun n t x => (timeH _ n t x).add ((J.dg n t).mul_const _),
    fun n t x => (timeH _ n t x).add ((J.dg n t).mul_const _),?_,rep,?_⟩⟩
  · intro n t x hx
    have spaceV := sobolevProfile_spatial hL _ _ _ (B.first (A n t)) (B.second _) x hx
    have spaceP := sobolevProfile_spatial hL _ _ _ (B.second (A n t)) (B.third _) x hx
    have sum : B.D (A n t)=f n t-B.P (A n t) := by
      rw [eq_sub_iff_add_eq,add_comm,B.sum,← e]
      exact add_sub_cancel_left .. 
    have thirdAe : ⇑(B.D (A n t)) =ᵐ[intervalMeasure L] fun s => -U (n+1) t s-X n t s := by
      rw [sum]
      filter_upwards [Lp.coeFn_sub (f n t) (B.P (A n t)), Lp.coeFn_sub (-J.z (n+1) t) (J.g n t • slopeState L),
        Lp.coeFn_neg (J.z (n+1) t),Lp.coeFn_smul (J.g n t) (slopeState L),slopeState_ae L,
        rep (n+1) t,slopeAe n t] with s h1 h2 hn hm hs hu hp
      change (f n t-B.P (A n t)) s = f n t s-B.P (A n t) s at h1
      change f n t s = (-J.z (n+1) t) s-(J.g n t • slopeState L) s at h2
      change (-J.z (n+1) t) s= -J.z (n+1) t s at hn
      change (J.g n t • slopeState L) s=J.g n t*(slopeState L s) at hm
      rw [h1,h2,hn,hm,hs,hu,hp]
      dsimp only [X]
      ring
    have hQa : ⇑(B.Q (A n t)) =ᵐ[intervalMeasure L] Q n t := sobolevProfile_ae hL _ _ (B.third (A n t))
    have hQw : HasIntervalWeakDeriv L (Q n t) (fun s => -U (n+1) t s-X n t s) :=
      (B.third (A n t)).congr_ae hQa thirdAe
    have spaceQ := derivativeWithin_of_weak_continuous hL (a := Q n t) (b := fun s => -U (n+1) t s-X n t s)
      ((contH (F B.Q B.D) n).comp (f := fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id))
      ((((cu (n+1)).comp (f := fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id)).neg).sub
        ((cx n).comp (f := fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id)))
      hQw x hx
    obtain ⟨s₁,s₂,_⟩ := neumannShape_jets L x
    exact ⟨spaceV.add (s₁.const_mul (J.g n t)).hasDerivWithinAt,
      spaceP.add (s₂.const_mul (J.g n t)).hasDerivWithinAt,spaceQ.add_const _⟩
  · intro n t
    obtain ⟨v0,vL,pL⟩ := B.traces (A n t)
    obtain ⟨a,b,c⟩ := neumannShape_traces hL
    change V n t 0=0 at v0
    change V n t L=0 at vL
    change P n t L=0 at pL
    simp [U,X,v0,vL,pL,a,b,c]

end KdVFull.Spectrum
