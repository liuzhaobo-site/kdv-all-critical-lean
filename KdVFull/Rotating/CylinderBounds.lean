module
public import KdVFull.Rotating.CylinderMoment
public import KdVFull.Rotating.Interpolation
public import KdVFull.Lift.TerminalBound

@[expose] public section
noncomputable section
open Real Set MeasureTheory KdV.Estimates KdVFull.Lift
namespace KdVFull.Rotating

def supFactor (L : ℝ) := sqrt L/L+2*sqrt L
def fluxFactor (L : ℝ) := 96*(2+4*(1/L+2)^2)

theorem h2_sup {L E : ℝ} (hL : 0 < L) {f v w : ℝ → ℝ}
    (df : ∀ x ∈ Icc 0 L, HasDerivAt f (v x) x)
    (dv : ∀ x ∈ Icc 0 L, HasDerivAt v (w x) x)
    (cw : ContinuousOn w (Icc 0 L)) (hE : spatialH2 L f v w ≤ E)
    {x : ℝ} (hx : x ∈ Icc 0 L) : |f x| ≤ supFactor L*E ∧ |v x| ≤ supFactor L*E := by
  have cv : ContinuousOn v (Icc 0 L) := fun z hz => (dv z hz).continuousAt.continuousWithinAt
  have e₁ : spatialH1 L f v ≤ spatialH2 L f v w := by
    apply Real.sqrt_le_sqrt
    linarith only [sq_nonneg (spatialL2 L w)]
  have e₂ : spatialH1 L v w ≤ spatialH2 L f v w := by
    apply Real.sqrt_le_sqrt
    linarith only [sq_nonneg (spatialL2 L f)]
  have hs : 0 ≤ supFactor L := by unfold supFactor; positivity
  exact ⟨(sobolev_interval hL df cv hx).trans (mul_le_mul_of_nonneg_left (e₁.trans hE) hs),
    (sobolev_interval hL dv cw hx).trans (mul_le_mul_of_nonneg_left (e₂.trans hE) hs)⟩

namespace LaxSliceData
variable {L T t : ℝ} (D : LaxSliceData L T t)

def deviation := fun x => D.field.val t x-1
def energy := spatialH2 L D.deviation (D.field.dx t) (D.field.dxx t)
def radius := spatialL2 L (D.h.v t)

theorem deviation_deriv {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasDerivAt D.deviation (D.field.dx t x) x :=
  (D.field.space t x (uIcc_of_le D.length_pos.le ▸ hx)).1.sub_const 1

theorem second_cont : ContinuousOn (D.field.dxx t) (Icc 0 L) :=
  fun z hz => (D.field.space t z (uIcc_of_le D.length_pos.le ▸ hz)).2.2.continuousAt.continuousWithinAt

theorem actual_sup {E : ℝ} (hE : D.energy ≤ E) {x : ℝ} (hx : x ∈ Icc 0 L) :
    |D.field.val t x-1| ≤ supFactor L*E ∧ |D.field.dx t x| ≤ supFactor L*E :=
  h2_sup D.length_pos (fun _ h => D.deviation_deriv h)
    (fun z hz => (D.field.space t z (uIcc_of_le D.length_pos.le ▸ hz)).2.1) D.second_cont hE hx

theorem primitive_bound {x : ℝ} (hx : x ∈ Icc 0 L) :
    |D.P.v t x| ≤ sqrt L*D.radius := by
  change |∫ y in L..x, D.h.v t y| ≤ _
  rw [intervalIntegral.integral_symm,abs_neg]
  exact ((intervalIntegral.abs_integral_le_integral_abs hx.2).trans
    (intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl (ae_of_all _ (fun y => abs_nonneg _))
      ((D.h.cv t).abs.intervalIntegrable ..))).trans (integral_abs_bound D.length_pos.le (D.h.cv t).continuousOn)

theorem actual_h {x : ℝ} (hx : x ∈ Icc 0 L) :
    D.h.v t x = 1/(D.field.val t x)^2-1 := by
  rw [(D.field_values t x).1,(D.original_values hx).1]

theorem actual_bx (x : ℝ) : D.b.x x =
    -(D.u.v t x)*(1+1/(D.u.v t x)^2)*D.field.dx t x*D.h.v t x := by
  let j := D.u.asJet x
  have hn : j.v ≠ 0 := D.nz t x
  change j.bDensity.x = -j.v*(1+1/j.v^2)*j.x*j.hDensity.v
  simp only [AiryJet.bDensity,AiryJet.hDensity,AiryJet.affineCombo,AiryJet.sq,AiryJet.prod,AiryJet.recip]
  field_simp
  ring

theorem bx_cont : Continuous D.b.x := by
  rw [show D.b.x = fun x => -(D.u.v t x)*(1+1/(D.u.v t x)^2)*D.field.dx t x*D.h.v t x from
    funext D.actual_bx]
  have cf := D.u.cv t
  have cr : Continuous (fun x => 1/(D.u.v t x)^2) :=
    continuous_const.div (cf.pow 2) (fun x => pow_ne_zero 2 (D.nz t x))
  exact (((cf.neg.mul (continuous_const.add cr)).mul (D.field.contX t)).mul (D.h.cv t))

/-- Interpolation applied directly to f−1 gives q mass proportional to the
actual h radius, including for slices with nonzero endpoint values. -/
theorem flux_mass {E : ℝ} (hE : D.energy ≤ E)
    (hu : ∀ x ∈ Icc 0 L, D.field.val t x ≤ 2) :
    (∫ z in 0..L, D.q z) ≤ fluxFactor L*E*D.radius := by
  let g := D.deviation
  let v := D.field.dx t
  let w := D.field.dxx t
  have h0 := D.length_pos.le
  have cv := D.field.contX t
  have cg : Continuous g := (D.field.cont.comp (continuous_const.prodMk continuous_id)).sub continuous_const
  have gv : spatialL2 L v ≤ D.energy := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    change _ ≤ (sqrt ((spatialL2 L g)^2+(spatialL2 L v)^2+(spatialL2 L w)^2))^2
    rw [sq_sqrt (by positivity)]
    linarith only [sq_nonneg (spatialL2 L g),sq_nonneg (spatialL2 L w)]
  have gw : spatialL2 L w ≤ D.energy := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    change _ ≤ (sqrt ((spatialL2 L g)^2+(spatialL2 L v)^2+(spatialL2 L w)^2))^2
    rw [sq_sqrt (by positivity)]
    linarith only [sq_nonneg (spatialL2 L g),sq_nonneg (spatialL2 L v)]
  have gn := gradient_square_interpolation D.length_pos (fun _ hx => D.deviation_deriv hx)
    (fun z hz => (D.field.space t z (uIcc_of_le h0 ▸ hz)).2.1) D.second_cont
    ((valueL2_le_H2 L g v w).trans hE) (gv.trans hE) (gw.trans hE)
  have Epos := (show 0 ≤ D.energy from Real.sqrt_nonneg _).trans hE
  have ratio (x : ℝ) (hx : x ∈ Icc 0 L) : |g x| ≤ 4*|D.h.v t x| := by
    let f := D.field.val t x
    have hp : 0 < f := by linarith only [D.positive x hx]
    have hF : f ≤ 2 := hu x hx
    have eq : g x = -(f^2/(f+1))*D.h.v t x := by
      rw [D.actual_h hx]
      change f-1 = -(f^2/(f+1))*(1/f^2-1)
      field_simp
      ring
    rw [eq,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ f^2/(f+1))]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_self_le_mul_self hp.le hF,hp]
  have gr : spatialL2 L g ≤ 4*D.radius := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (sqrt_nonneg _))
    change (spatialL2 L g)^2 ≤ (4*spatialL2 L (D.h.v t))^2
    rw [mul_pow,spatialL2_sq h0,spatialL2_sq h0,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on h0 ((cg.pow 2).intervalIntegrable ..)
      ((((D.h.cv t).pow 2).intervalIntegrable ..).const_mul _)
    intro x hx
    change (g x)^2 ≤ 4^2*(D.h.v t x)^2
    have H := mul_self_le_mul_self (abs_nonneg _) (ratio x hx)
    nlinarith only [H,sq_abs (g x),sq_abs (D.h.v t x)]
  have qm : (∫ z in 0..L, D.q z) ≤ 24*(spatialL2 L v)^2 := by
    rw [spatialL2_sq h0,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on h0 (D.q_cont.intervalIntegrable ..)
      (((cv.pow 2).intervalIntegrable ..).const_mul _)
    intro x hx
    let f := D.u.v t x
    have hf : 1/2 < f := by dsimp [f]; rw [(D.original_values hx).1]; exact D.positive x hx
    have hf₀ : 0 < f := by linarith
    change 6*(v x/f)^2 ≤ 24*(v x)^2
    rw [div_pow]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by norm_num : (0:ℝ)≤1/2) hf.le)
      (sq_nonneg (v x))]
  calc
    _ ≤ 24*(spatialL2 L v)^2 := qm
    _ ≤ 24*((2+4*(1/L+2)^2)*spatialL2 L g*E) := mul_le_mul_of_nonneg_left gn (by norm_num)
    _ ≤ 24*((2+4*(1/L+2)^2)*(4*D.radius)*E) := by gcongr
    _ = fluxFactor L*E*D.radius := by unfold fluxFactor; ring

end LaxSliceData
end KdVFull.Rotating
