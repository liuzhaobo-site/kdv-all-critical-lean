module
public import KdV.Moment.Green
public import KdV.Moment.Balance

@[expose] public section

open Set MeasureTheory
namespace KdVFull.Rotating

/-- A smooth time slice supplying its spatial and temporal derivatives.
All derivatives entering the Green identity are tested only on the segment. -/
structure Slice (L t : ℝ) where
  v : ℝ → ℝ → ℝ
  dt : ℝ → ℝ → ℝ
  x : ℝ → ℝ
  xx : ℝ → ℝ
  xxx : ℝ → ℝ
  cont : Continuous (Function.uncurry v)
  contDt : Continuous (Function.uncurry dt)
  time : ∀ z ∈ uIcc 0 L, ∀ r, HasDerivAt (fun s => v s z) (dt r z) r
  space : ∀ z ∈ uIcc 0 L, HasDerivAt (v t) (x z) z ∧
    HasDerivAt x (xx z) z ∧ HasDerivAt xx (xxx z) z
  contXXX : ContinuousOn xxx (uIcc 0 L)

namespace Slice
def airy {L t : ℝ} (u : Slice L t) (z : ℝ) := u.dt t z + u.x z + u.xxx z
noncomputable def flux {L t : ℝ} (a u : Slice L t) (F : ℝ → ℝ) (z : ℝ) :=
  a.v t z * F z - KdV.Moment.greenFlux (a.v t) a.x a.xx (u.v t) u.x u.xx z
end Slice

/-- If Ku=S+Fₓ, the weight A contributes bulk A S−AₓF+(KA)u.
Both the time derivative of the integral and its two endpoint fluxes are explicit. -/
theorem weighted_test {L t : ℝ} (a u : Slice L t) (S F Fx : ℝ → ℝ)
    (hF : ∀ z ∈ uIcc 0 L, HasDerivAt F (Fx z) z)
    (hK : ∀ z ∈ uIcc 0 L, u.airy z = S z+Fx z)
    (hi : IntervalIntegrable (fun z => a.v t z*S z-a.x z*F z+a.airy z*u.v t z) volume 0 L)
    (hf : IntervalIntegrable (fun z => a.x z*F z+a.v t z*Fx z-
      ((a.x z+a.xxx z)*u.v t z+a.v t z*(u.x z+u.xxx z))) volume 0 L) :
    HasDerivAt (fun s => ∫ z in 0..L, a.v s z*u.v s z)
      ((∫ z in 0..L, a.v t z*S z-a.x z*F z+a.airy z*u.v t z)
        + (a.flux u F L-a.flux u F 0)) t := by
  let V := fun s z => a.v s z*u.v s z
  let rate := fun s z => a.dt s z*u.v s z+a.v s z*u.dt s z
  have hv (s : ℝ) : Continuous (V s) :=
    (a.cont.comp (continuous_const.prodMk continuous_id)).mul
      (u.cont.comp (continuous_const.prodMk continuous_id))
  have hr : Continuous (Function.uncurry rate) :=
    (a.contDt.mul u.cont).add (a.cont.mul u.contDt)
  have ht : ∀ z ∈ uIcc 0 L, ∀ s, HasDerivAt (fun r => V r z) (rate s z) s :=
    fun z hz s => (a.time z hz s).mul (u.time z hz s)
  have d := KdV.Moment.integral_time_derivative 0 L t V rate hv hr ht
  let bulk := fun z => a.v t z*S z-a.x z*F z+a.airy z*u.v t z
  let flux' := fun z => a.x z*F z+a.v t z*Fx z-
      ((a.x z+a.xxx z)*u.v t z+a.v t z*(u.x z+u.xxx z))
  have df (z : ℝ) (hz : z ∈ uIcc 0 L) : HasDerivAt (a.flux u F) (flux' z) z := by
    obtain ⟨a₁,a₂,a₃⟩ := a.space z hz
    obtain ⟨u₁,u₂,u₃⟩ := u.space z hz
    exact (a₁.mul (hF z hz)).sub (KdV.Moment.greenFlux_derivative a₁ a₂ a₃ u₁ u₂ u₃)
  have heq : (∫ z in 0..L, rate t z) = (∫ z in 0..L, bulk z) +
      (a.flux u F L - a.flux u F 0) := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt df hf, ← intervalIntegral.integral_add hi hf]
    apply intervalIntegral.integral_congr
    intro z hz
    dsimp [rate,bulk,flux',Slice.airy]
    have h := hK z hz
    unfold Slice.airy at h
    linear_combination a.v t z*h
  rw [← heq]
  exact d

/-- Algebraic product rule for the Pb and P² tests in Eq. J-def.
p₁=h, p₂=hₓ, p₃=hₓₓ. kp and kb are the input PDEs for P and b. -/
theorem primitive_product_rules (P h hx hxx Pt b bx bxx bxxx bt q qx hL : ℝ)
    (kp : Pt+h+hxx = hL+q*(1+h)) (kb : bt+bx+bxxx = qx*(1+b)+q*bx) :
    (Pt*b+P*bt)+(h*b+P*bx)+(hxx*b+3*hx*bx+3*h*bxx+P*bxxx) =
      -q*(h-b)+hL*b + (h*q*(1+b)+P*qx*(1+b)+P*q*bx+3*hx*bx+3*h*bxx) ∧
    2*P*Pt + 2*P*h + (2*P*hxx+6*h*hx) =
      2*P*(hL+q*(1+h))+6*h*hx := by
  constructor
  · linear_combination b*kp + P*kb
  · linear_combination 2*P*kp

/-- Sum of the four Green bulk terms after pairing h−b, Pb, b and P²
with H, −Hₓ, κ and κw. The dangerous Hₓq(h−b) cancels identically. -/
theorem four_test_bulk (H₁ H₂ h b bx P q hL k kp w w₁ w₃ : ℝ) :
    (-H₁*q*(h-b)) + ((-H₁)*(-q*(h-b)+hL*b)+H₂*(P*q*(1+b)+3*h*bx)) +
      kp*b + (k*w*(2*P*(hL+q*(1+h)))-k*w₁*(3*h^2)+(kp*w+k*(w₁+w₃))*P^2)
    = kp*(b+w*P^2) + H₂*(P*q*(1+b)+3*h*bx)-H₁*hL*b +
      k*((w₁+w₃)*P^2-3*w₁*h^2+2*w*P*(hL+q*(1+h))) := by ring

end KdVFull.Rotating
