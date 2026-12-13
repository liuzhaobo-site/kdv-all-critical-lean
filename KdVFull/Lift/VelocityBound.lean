module
public import KdVFull.Lift.SpatialInterpolation

@[expose] public section
namespace KdVFull.Lift
open Set MeasureTheory intervalIntegral

noncomputable def spatialL1 (L : ℝ) (g : ℝ → ℝ) := ∫ x in 0..L, |g x|

/-- Estimate the actual time velocity in the Lax pair in L¹. Only the
L¹ spatial norms of a and aₓ occur in the coefficients. -/
theorem velocity_L1 {L : ℝ} (hL : 0 < L) {a ax g v w u : ℝ → ℝ}
    (ca : ContinuousOn a (Icc 0 L)) (cx : ContinuousOn ax (Icc 0 L))
    (dg : ∀ x ∈ Icc 0 L, HasDerivAt g (v x) x)
    (dv : ∀ x ∈ Icc 0 L, HasDerivAt v (w x) x)
    (hw : ∀ x ∈ Icc 0 L, w x = -a x*(1+g x))
    (hu : ∀ x ∈ Icc 0 L, u x = ax x*(1+g x)-(1+2*a x)*v x)
    (ha : spatialL1 L a ≤ 1) (hsmall : 4*L*spatialL1 L a ≤ 1/2) :
    spatialL1 L u ≤
      ((66/L)*spatialL1 L ax + (L+2)*(16/L^2+132/L))*spatialL1 L g +
        ((1+8*L)*spatialL1 L ax+4*(L+2)*spatialL1 L a) := by
  let A := spatialL1 L a
  let X := spatialL1 L ax
  let G := spatialL1 L g
  let M := 66/L*G+8*L*A
  let V := (16/L^2+132/L)*G+4*A
  have cg : ContinuousOn g (Icc 0 L) := fun x hx => (dg x hx).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (Icc 0 L) := fun x hx => (dv x hx).continuousAt.continuousWithinAt
  have cu : ContinuousOn u (Icc 0 L) :=
    ((cx.mul (continuousOn_const.add cg)).sub
      ((continuousOn_const.add (continuousOn_const.mul ca)).mul cv)).congr hu
  have cX : ContinuousOn (fun x => (1+M)*|ax x|) (uIcc 0 L) :=
    continuousOn_const.mul (uIcc_of_le hL.le ▸ cx.abs)
  have cA : ContinuousOn (fun x => 2*|a x|) (uIcc 0 L) :=
    continuousOn_const.mul (uIcc_of_le hL.le ▸ ca.abs)
  have cV : ContinuousOn (fun x => V*(1+2*|a x|)) (uIcc 0 L) :=
    continuousOn_const.mul (continuousOn_const.add cA)
  have bound (x : ℝ) (hx : x ∈ Icc 0 L) :
      |u x| ≤ (1+M)*|ax x|+V*(1+2*|a x|) := by
    obtain ⟨gx,vx⟩ := unanchored_bounds hL ca dg dv hw ha hsmall hx
    change |g x| ≤ M at gx
    change |v x| ≤ V at vx
    rw [hu x hx]
    have oneg : |1+g x| ≤ 1+M := (abs_add_le _ _).trans (by simpa using add_le_add_left gx 1)
    have onea : |1+2*a x| ≤ 1+2*|a x| := by simpa [abs_mul] using abs_add_le (1:ℝ) (2*a x)
    calc
      _ ≤ |ax x*(1+g x)|+|(1+2*a x)*v x| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul,abs_mul]
        grw [oneg,onea,vx]
        ring_nf
        exact le_rfl
  have h := integral_mono_on (μ := volume) hL.le (uIcc_of_le hL.le ▸ cu.abs).intervalIntegrable
    (cX.add cV).intervalIntegrable bound
  simp only [Pi.add_apply] at h
  rw [integral_add cX.intervalIntegrable cV.intervalIntegrable,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_add intervalIntegrable_const cA.intervalIntegrable,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at h
  change spatialL1 L u ≤ (1+M)*X+V*(L+2*A) at h
  change A ≤ 1 at ha
  have Gpos : 0 ≤ G := integral_nonneg_of_forall hL.le (fun x => abs_nonneg (g x))
  have Apos : 0 ≤ A := integral_nonneg_of_forall hL.le (fun x => abs_nonneg (a x))
  have Xpos : 0 ≤ X := integral_nonneg_of_forall hL.le (fun x => abs_nonneg (ax x))
  have Vpos : 0 ≤ V := by dsimp [V]; positivity
  have hv := mul_le_mul_of_nonneg_left (show L+2*A ≤ L+2 by linarith) Vpos
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (show 0 ≤ 8*L by positivity)) Xpos
  change _ ≤ ((66/L)*X+(L+2)*(16/L^2+132/L))*G+((1+8*L)*X+4*(L+2)*A)
  dsimp only [M,V] at hv h
  nlinarith only [h,hv,hm]

end KdVFull.Lift
