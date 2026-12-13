module
public import KdV.Estimates.Sobolev
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace KdVFull.Lift
open Set MeasureTheory intervalIntegral KdV.Estimates

private theorem variation {L : ℝ} {g v : ℝ → ℝ}
    (dg : ∀ x ∈ Icc 0 L, HasDerivAt g (v x) x) (cv : ContinuousOn v (Icc 0 L))
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    |g x-g 0| ≤ ∫ s in 0..L, |v s| := by
  have sub : uIcc 0 x ⊆ Icc 0 L := by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2
  rw [← integral_eq_sub_of_hasDerivAt (fun s hs => dg s (sub hs)) (cv.mono sub).intervalIntegrable]
  exact (abs_integral_le_integral_abs hx.1).trans (integral_mono_interval le_rfl hx.1 hx.2
    (ae_of_all _ (fun s => abs_nonneg (v s))) (uIcc_of_le (hx.1.trans hx.2) ▸ cv.abs).intervalIntegrable)

/-- An unanchored spatial interpolation estimate. No endpoint values of the
first derivative, and no pointwise bound on the potential, enter the input. -/
theorem gradient_interpolation {L : ℝ} (hL : 0 < L) {g v w : ℝ → ℝ}
    (dg : ∀ x ∈ Icc 0 L, HasDerivAt g (v x) x)
    (dv : ∀ x ∈ Icc 0 L, HasDerivAt v (w x) x) (cw : ContinuousOn w (Icc 0 L))
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    |v x| ≤ 16 / L^2 * (∫ s in 0..L, |g s|) + 2 * ∫ s in 0..L, |w s| := by
  have cg : ContinuousOn g (Icc 0 L) := fun s hs => (dg s hs).continuousAt.continuousWithinAt
  let N := ∫ s in 0..L, |g s|
  have near {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ L) (hab : b-a = L/4) :
      ∃ z ∈ Icc a b, |g z| ≤ 4*N/L := by
    have hab' : a ≤ b := by linarith
    have sub := Icc_subset_Icc ha hb
    obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab') (cg.abs.mono sub)
    refine ⟨z,hz, (le_div_iff₀ hL).2 ?_⟩
    have small := integral_mono_on (μ := volume) (f := fun _ => |g z|) (g := fun q => |g q|)
      hab' intervalIntegrable_const (uIcc_of_le hab' ▸ cg.abs.mono sub).intervalIntegrable
      (fun q hq => hm hq)
    rw [intervalIntegral.integral_const,smul_eq_mul,hab] at small
    have subinterval := integral_mono_interval (μ := volume) ha hab' hb (ae_of_all _ (fun s => abs_nonneg (g s)))
      (uIcc_of_le hL.le ▸ cg.abs).intervalIntegrable
    change _ ≤ N at subinterval
    linarith only [small,subinterval]
  obtain ⟨p,hp,hpv⟩ := near (a := 0) (b := L/4) le_rfl (by linarith) (by ring)
  obtain ⟨q,hq,hqv⟩ := near (a := 3*L/4) (b := L) (by linarith) le_rfl (by ring)
  have hpq : p < q := by linarith [hp.2,hq.1]
  have sub := Icc_subset_Icc hp.1 hq.2
  obtain ⟨c,hc,hslope⟩ := exists_hasDerivAt_eq_slope g v hpq (cg.mono sub)
    (fun y hy => dg y (sub ⟨hy.1.le,hy.2.le⟩))
  have hc' : c ∈ Icc 0 L := sub ⟨hc.1.le,hc.2.le⟩
  have vc : |v c| ≤ 16/L^2*N := by
    have h := abs_sub (g q) (g p)
    have eq := congrArg abs ((eq_div_iff (sub_ne_zero.mpr hpq.ne')).1 hslope)
    rw [abs_mul,abs_of_pos (sub_pos.mpr hpq)] at eq
    have sep : L/2 ≤ q-p := by linarith [hp.2,hq.1]
    have hprod := mul_le_mul_of_nonneg_left sep (abs_nonneg (v c))
    have hL2 : 0 < L^2 := sq_pos_of_pos hL
    rw [div_mul_eq_mul_div,le_div_iff₀ hL2]
    have hp' := (le_div_iff₀ hL).mp hpv
    have hq' := (le_div_iff₀ hL).mp hqv
    nlinarith only [mul_le_mul_of_nonneg_right (hprod.trans (eq.le.trans h)) hL.le,hp',hq']
  have two : |v x| ≤ |v x-v 0|+|v c-v 0|+|v c| := by
    calc
      _ = |(v x-v 0)+(v 0-v c)+v c| := by congr 1; ring
      _ ≤ _ := by
        simpa [abs_sub_comm (v 0) (v c)] using
          (abs_add_le ((v x-v 0)+(v 0-v c)) (v c)).trans
            (add_le_add_left (abs_add_le (v x-v 0) (v 0-v c)) _)
  change _ ≤ 16/L^2*N + _
  linarith only [two,variation dv cw hx,variation dv cw hc',vc]

/-- Bound the value at every point in terms of the two L¹ quantities
already used for the derivative. No value at a boundary is prescribed. -/
theorem value_interpolation {L : ℝ} (hL : 0 < L) {g v w : ℝ → ℝ}
    (dg : ∀ x ∈ Icc 0 L, HasDerivAt g (v x) x)
    (dv : ∀ x ∈ Icc 0 L, HasDerivAt v (w x) x) (cw : ContinuousOn w (Icc 0 L))
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    |g x| ≤ 33/L*(∫ s in 0..L, |g s|) + 4*L*∫ s in 0..L, |w s| := by
  let G := ∫ s in 0..L, |g s|
  let W := ∫ s in 0..L, |w s|
  let V := 16/L^2*G+2*W
  have cg : ContinuousOn g (Icc 0 L) := fun u hu => (dg u hu).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (Icc 0 L) := fun u hu => (dv u hu).continuousAt.continuousWithinAt
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le) cg.abs
  have hb := integral_mono_on (μ := volume) (f := fun _ => |g r|) (g := fun u => |g u|)
    hL.le intervalIntegrable_const (uIcc_of_le hL.le ▸ cg.abs).intervalIntegrable (fun u hu => hm hu)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hb
  have hmin : |g r| ≤ G/L := (le_div_iff₀ hL).mpr (by simpa only [mul_comm |g r| L] using hb)
  have iv := integral_mono_on (μ := volume) (f := fun u => |v u|) (g := fun _ => V)
    hL.le (uIcc_of_le hL.le ▸ cv.abs).intervalIntegrable intervalIntegrable_const
    (fun u hu => gradient_interpolation hL dg dv cw hu)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at iv
  have tri : |g x| ≤ |g x-g 0|+|g r-g 0|+|g r| := by
    calc
      _ = |(g x-g 0)+(g 0-g r)+g r| := by congr 1; ring
      _ ≤ _ := by
        simpa [abs_sub_comm (g 0) (g r)] using
          (abs_add_le ((g x-g 0)+(g 0-g r)) (g r)).trans
            (add_le_add_left (abs_add_le (g x-g 0) (g 0-g r)) _)
  calc
    _ ≤ 2*(L*V)+G/L := by linarith only [tri,variation dg cv hx,variation dg cv hr,iv,hmin]
    _ = _ := by change 2*(L*(16/L^2*G+2*W))+G/L = 33/L*G+4*L*W; field_simp; ring

/-- Absorb the potential in the spatial equation away from the anchored
terminal slice. The resulting constants only involve the interval length. -/
theorem unanchored_bounds {L : ℝ} (hL : 0 < L) {a g v w : ℝ → ℝ}
    (ca : ContinuousOn a (Icc 0 L))
    (dg : ∀ x ∈ Icc 0 L, HasDerivAt g (v x) x)
    (dv : ∀ x ∈ Icc 0 L, HasDerivAt v (w x) x)
    (hw : ∀ x ∈ Icc 0 L, w x = -a x*(1+g x))
    (ha : (∫ s in 0..L, |a s|) ≤ 1)
    (hsmall : 4*L*(∫ s in 0..L, |a s|) ≤ 1/2) {x : ℝ} (hx : x ∈ Icc 0 L) :
    |g x| ≤ 66/L*(∫ s in 0..L, |g s|) + 8*L*(∫ s in 0..L, |a s|) ∧
    |v x| ≤ (16/L^2+132/L)*(∫ s in 0..L, |g s|) + 4*(∫ s in 0..L, |a s|) := by
  let A := ∫ s in 0..L, |a s|
  let G := ∫ s in 0..L, |g s|
  let W := ∫ s in 0..L, |w s|
  have cg : ContinuousOn g (Icc 0 L) := fun u hu => (dg u hu).continuousAt.continuousWithinAt
  have cw : ContinuousOn w (Icc 0 L) := (ca.neg.mul (continuousOn_const.add cg)).congr hw
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) cg.abs
  let M := |g r|
  have hM : 0 ≤ M := abs_nonneg _
  have hW : 0 ≤ W := integral_nonneg_of_forall hL.le (fun s => abs_nonneg (w s))
  have hG : 0 ≤ G := integral_nonneg_of_forall hL.le (fun s => abs_nonneg (g s))
  have hA : 0 ≤ A := integral_nonneg_of_forall hL.le (fun s => abs_nonneg (a s))
  have curvature : W ≤ (1+M)*A := by
    have h := integral_mono_on (μ := volume) (f := fun s => |w s|) (g := fun s => (1+M)*|a s|)
      hL.le (uIcc_of_le hL.le ▸ cw.abs).intervalIntegrable
      (continuousOn_const.mul (uIcc_of_le hL.le ▸ ca.abs)).intervalIntegrable
      (fun s hs => by
        rw [hw s hs, abs_mul,abs_neg,mul_comm]
        exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
          (by simpa using add_le_add_left (hm hs) 1)) (abs_nonneg _))
    rwa [intervalIntegral.integral_const_mul] at h
  have vmax : M ≤ 33/L*G+4*L*W := value_interpolation hL dg dv cw hr
  have gmax : M ≤ 66/L*G+8*L*A := by
    change 4*L*A ≤ 1/2 at hsmall
    rw [div_eq_mul_inv 33 L] at vmax
    rw [div_eq_mul_inv 66 L]
    nlinarith only [vmax,mul_le_mul_of_nonneg_left curvature (show 0 ≤ 4*L by positivity),
      mul_le_mul_of_nonneg_right hsmall hM]
  have wmax : W ≤ 2*A+66/L*G := by
    change A ≤ 1 at ha
    change 4*L*A ≤ 1/2 at hsmall
    have bound := mul_le_mul_of_nonneg_right ha (show 0 ≤ 66/L*G by positivity)
    nlinarith only [curvature, mul_le_mul_of_nonneg_right gmax hA,
      bound,mul_le_mul_of_nonneg_right hsmall hA]
  constructor
  · exact (hm hx).trans gmax
  · have hv : |v x| ≤ 16/L^2*G+2*W := gradient_interpolation hL dg dv cw hx
    change _ ≤ (16/L^2+132/L)*G+4*A
    rw [div_eq_mul_inv 66 L] at wmax
    rw [div_eq_mul_inv 132 L]
    linarith only [hv,wmax]

end KdVFull.Lift
