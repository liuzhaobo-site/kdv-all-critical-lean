module
public import KdVFull.Linear.PositiveResolvent
public import KdV.Operator.AdjointKernel

@[expose] public section
noncomputable section
open Set Filter MeasureTheory intervalIntegral KdV
open scoped Topology ContDiff RealInnerProductSpace
namespace KdVFull.Linear

/-- A closed-interval solution of w−w'−w'''=χ, with adjoint boundary data. -/
structure PositiveAdjoint {L : ℝ} (χ : SmoothInput L) where
  w : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  dw : ∀ x ∈ Icc 0 L, HasDerivWithinAt w (p x) (Icc 0 L) x
  dp : ∀ x ∈ Icc 0 L, HasDerivWithinAt p (q x) (Icc 0 L) x
  dq : ∀ x ∈ Icc 0 L, HasDerivWithinAt q (w x-p x-χ x) (Icc 0 L) x
  boundary : w 0=0 ∧ w L=0 ∧ p 0=0

theorem positive_adjoint_exists {L : ℝ} (hL : 0 < L) (χ : SmoothInput L) :
    Nonempty (PositiveAdjoint χ) := by
  let b := fun x => χ (L-x)
  have cb : Continuous b := χ.contDiff.continuous.comp (continuous_const.sub continuous_id)
  obtain ⟨S,s0⟩ := shooting_boundary_exists hL zero_lt_one (continuousOn_interval_memLp cb.continuousOn)
  let d := fun x => b x-S.p x-1*S.v x
  have cp : ContinuousOn S.p (Icc 0 L) := fun x hx => (S.dp x hx).continuousWithinAt
  have cv : ContinuousOn S.v (Icc 0 L) := fun x hx => (S.dv x hx).continuousWithinAt
  have cd : ContinuousOn d (Icc 0 L) := (cb.continuousOn.sub cp).sub (continuousOn_const.mul cv)
  let g := fun u => d (projIcc 0 L hL.le u)
  have cg : Continuous g := (continuousOn_iff_continuous_domRestrict.mp cd).comp continuous_projIcc
  have eqg {x : ℝ} (hx : x ∈ Icc 0 L) : g x=d x := by simp [g,projIcc_of_mem hL.le hx]
  have dq (x) (hx : x ∈ Icc 0 L) : HasDerivWithinAt S.q (d x) (Icc 0 L) x := by
    have J := integral_hasDerivAt_right (cg.intervalIntegrable 0 x)
      cg.stronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt
    rw [eqg hx] at J
    apply ((J.const_add (S.q 0)).hasDerivWithinAt).congr_of_mem _ hx
    intro t ht
    have i : (∫ u in 0..t, g u) = ∫ u in 0..t, d u :=
      integral_congr fun u hu => eqg ((Icc_subset_Icc_right ht.2) (uIcc_of_le ht.1 ▸ hu))
    rw [i]; exact (eq_add_of_sub_eq' (S.dq t ht))
  have maps : MapsTo (fun x => L-x) (Icc 0 L) (Icc 0 L) := fun x hx => ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  let w := fun x => S.v (L-x)
  let p := fun x => -S.p (L-x)
  let q := fun x => S.q (L-x)
  refine ⟨⟨w,p,q,?_,?_,?_,by simp [w,p,S.vL,S.pL,s0]⟩⟩
  · intro x hx
    have H := (S.dv _ (maps hx)).comp x ((hasDerivAt_id x).const_sub L).hasDerivWithinAt maps
    simpa [w,p,Function.comp_def] using H
  · intro x hx
    have H := ((S.dp _ (maps hx)).comp x ((hasDerivAt_id x).const_sub L).hasDerivWithinAt maps).neg
    simpa [q,p,Function.comp_def,Pi.neg_def] using H
  · intro x hx
    have H := (dq _ (maps hx)).comp x ((hasDerivAt_id x).const_sub L).hasDerivWithinAt maps
    simp only [Function.comp_def,d,b,one_mul,sub_sub_cancel,mul_neg_one] at H
    convert H using 1
    dsimp [w,p]; ring

namespace PositiveAdjoint
variable {L : ℝ} {χ : SmoothInput L} (W : PositiveAdjoint χ)

theorem smooth (hL : 0 < L) : ContDiffOn ℝ 3 W.w (Icc 0 L) := by
  let I := Icc 0 L
  have up {n : ℕ} {a b : ℝ → ℝ} (da : ∀ x ∈ I, HasDerivWithinAt a (b x) I x) (cb : ContDiffOn ℝ n b I) :
      ContDiffOn ℝ ((n:ℕ∞ω)+1) a I := by
    apply (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hL)).mpr
    refine ⟨fun x hx => (da x hx).differentiableWithinAt,by simp,?_⟩
    exact cb.congr fun x hx => (da x hx).derivWithin (uniqueDiffOn_Icc hL x hx)
  have cw : ContinuousOn W.w I := fun x hx => (W.dw x hx).continuousWithinAt
  have cp : ContinuousOn W.p I := fun x hx => (W.dp x hx).continuousWithinAt
  have cd : ContDiffOn ℝ 0 (fun x => W.w x-W.p x-χ x) I := contDiffOn_zero.mpr ((cw.sub cp).sub χ.contDiff.continuous.continuousOn)
  exact up (n := 2) W.dw (up (n := 1) W.dp (up (n := 0) W.dq cd))

def timeTest (a : ℝ → ℝ) : SpaceTimeField := fun z => a z.1*W.w z.2

theorem spatial_rate (hL : 0 < L) (a : ℝ → ℝ) (t x : ℝ) (hx : x ∈ Icc 0 L) :
    dxField L 1 (W.timeTest a) t x = a t*W.p x ∧
    dxField L 3 (W.timeTest a) t x = a t*(W.w x-W.p x-χ x) := by
  have dw : EqOn (derivWithin W.w (Icc 0 L)) W.p (Icc 0 L) :=
    fun x hx => (W.dw x hx).derivWithin (uniqueDiffOn_Icc hL _ hx)
  have dp : EqOn (derivWithin W.p (Icc 0 L)) W.q (Icc 0 L) :=
    fun x hx => (W.dp x hx).derivWithin (uniqueDiffOn_Icc hL _ hx)
  have d2 : EqOn (derivWithin (derivWithin W.w (Icc 0 L)) (Icc 0 L)) W.q (Icc 0 L) :=
    fun x hx => (derivWithin_congr dw (dw hx)).trans (dp hx)
  unfold dxField timeTest
  simp only [iteratedDerivWithin_const_mul_field]
  simp only [iteratedDerivWithin_succ (n := 2),iteratedDerivWithin_succ (n := 1),iteratedDerivWithin_one]
  exact ⟨congrArg (a t* ·) (dw hx),congrArg (a t* ·) ((derivWithin_congr d2 (d2 hx)).trans
    ((W.dq x hx).derivWithin (uniqueDiffOn_Icc hL _ hx)))⟩

theorem test {T : ℝ} (hL : 0 < L) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ht : a T=0) :
    AdjointTest L T (W.timeTest a) := by
  refine ⟨?_,fun x _ => by simp [timeTest,ht],?_⟩
  · apply ((ha.of_le (by simp : (3:ℕ∞ω)≤∞)).comp contDiff_fst).contDiffOn.mul
    exact (W.smooth hL).comp contDiff_snd.contDiffOn (fun _ hp => hp.2)
  · intro t _
    exact ⟨by simp [timeTest,W.boundary.1],by simp [timeTest,W.boundary.2.1],
      by rw [(W.spatial_rate hL a t 0 ⟨le_rfl,hL.le⟩).1,W.boundary.2.2,mul_zero]⟩

end PositiveAdjoint
end KdVFull.Linear
