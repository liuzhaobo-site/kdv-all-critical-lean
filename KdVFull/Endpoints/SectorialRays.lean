module
public import KdVFull.Endpoints.ComplexSectorial
public import KdVFull.Endpoints.HankelPower
public import KdVFull.Endpoints.SectorialSymbols

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 14
open Set KdV MeasureTheory Complex
namespace KdVFull.Endpoints
variable {L : ℝ} (hL : 0<L)
local notation "S" => (1-complexPositiveResolvent hL 1)
local notation "Op" => (IntervalCL2 L →L[ℂ] IntervalCL2 L)

/-- Resolvent integrand after moving A(1+A)⁻¹ onto the input.
In logarithmic variables the Jacobian contributes a factor exp(w). -/
def sectorShiftKernel (α : ℝ) (w : ℂ) : Op :=
  Complex.exp ((α:ℂ)*w) • ((-rightResolvent hL (-Complex.exp w))*S)

private theorem ray_diff (α : ℝ) (w : ℂ) (hw : Real.cos w.im≤ -(1/2:ℝ)) :
    DifferentiableAt ℂ (sectorShiftKernel hL α) w := by
  have p : 0<(-Complex.exp w).re := by
    rw [Complex.neg_re,Complex.exp_re]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith))
  have hd : DifferentiableAt ℂ (fun z => rightResolvent hL (-Complex.exp z)) w :=
    (rightResolvent_hasDerivAt hL p).differentiableAt.comp w Complex.differentiableAt_exp.neg
  exact (Complex.differentiableAt_exp.comp w ((differentiableAt_const (α:ℂ)).mul differentiableAt_id)).smul
    (hd.neg.mul (differentiableAt_const S))

private theorem ray_bound (α x θ : ℝ) (hw : Real.cos θ≤ -(1/2:ℝ)) :
    ‖sectorShiftKernel hL α ((x:ℂ)+(θ:ℂ)*I)‖≤stripEnvelope α 4 x := by
  let w : ℂ := (x:ℂ)+(θ:ℂ)*I
  have e : w.re=x := by simp [w]
  obtain ⟨a,b⟩ := rightResolvent_regularized_exp_bound hL (w:=w) (by simpa [w] using hw)
  rw [Complex.norm_exp,e] at b
  change ‖sectorShiftKernel hL α w‖≤_
  rw [sectorShiftKernel,norm_smul,norm_exp_log_power,e,neg_mul,norm_neg]
  exact envelope_of_two_bounds (mul_le_mul_of_nonneg_left (a.trans (by norm_num)) (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le)

theorem sectorShiftKernel_integrable {α : ℝ} (ha : α∈Ioo 0 1) {θ : ℝ} (hθ : Real.cos θ≤ -(1/2:ℝ)) :
    Integrable (fun x : ℝ => sectorShiftKernel hL α ((x:ℂ)+(θ:ℂ)*I)) :=
  integrable_logRay_of_bound ha (continuous_iff_continuousAt.mpr (fun x =>
    (ray_diff hL α _ (by simpa using hθ)).continuousAt.comp
      ((Complex.continuous_ofReal.add continuous_const).continuousAt (x:=x)))) (fun x => ray_bound hL α x θ hθ)

private theorem ray_move {α : ℝ} (ha : α∈Ioo 0 1) {a b : ℝ}
    (h : ∀ θ∈uIcc a b, Real.cos θ≤ -(1/2:ℝ)) :
    (∫ x : ℝ, sectorShiftKernel hL α ((x:ℂ)+(a:ℂ)*I)) =
      ∫ x : ℝ, sectorShiftKernel hL α ((x:ℂ)+(b:ℂ)*I) := by
  obtain ⟨h₀,h₁,h₂⟩ := stripEnvelope_properties ha 4
  exact logarithmicRay_deformation _ a b (fun z hz => ray_diff hL α z (h _ hz)) _ h₀ h₁ h₂
    (fun x t ht => ray_bound hL α x t (h t ht))

private theorem ray_at_bank (α θ x : ℝ) (hθ : Complex.exp ((θ:ℂ)*I) = -1) :
    sectorShiftKernel hL α ((x:ℂ)+(θ:ℂ)*I) = -hankelBank hL α θ x := by
  have e : -Complex.exp ((x:ℂ)+(θ:ℂ)*I) = (Real.exp x:ℂ) := by
    rw [Complex.exp_add,hθ,Complex.ofReal_exp]
    ring
  rw [sectorShiftKernel,e,rightResolvent_ofReal hL (Real.exp_pos x),neg_mul,smul_neg,hankelBank]

/-- Standard lower-minus-upper sectorial orientation, with the physical resolvent.
Both rays are absolutely convergent. Deforming each ray on its own side of the
negative axis recovers the principal-branch jump and the bounded real-axis operator. -/
theorem sectorShiftKernel_dunford {α : ℝ} (ha : α∈Ioo 0 1) :
    ((2*(Real.pi:ℂ)*I)⁻¹) •
      ((∫ x : ℝ, sectorShiftKernel hL α ((x:ℂ)+((-dunfordAngle:ℝ):ℂ)*I))-
       (∫ x : ℝ, sectorShiftKernel hL α ((x:ℂ)+(dunfordAngle:ℂ)*I))) = regularizedFraction hL α := by
  have lo := ray_move hL ha (a:= -dunfordAngle) (b:= -Real.pi) (by
    intro θ h
    rw [uIcc_comm,uIcc_of_le (neg_le_neg dunfordAngle_lt_pi.le)] at h
    have hθ : θ≤0 := h.2.trans (neg_nonpos.mpr dunfordAngle_pos.le)
    apply cos_outer <;> rw [abs_of_nonpos hθ] <;> linarith [h.1,h.2])
  have hi := ray_move hL ha (a:=dunfordAngle) (b:=Real.pi) (by
    intro θ h
    rw [uIcc_of_le dunfordAngle_lt_pi.le] at h
    have hθ := dunfordAngle_pos.le.trans h.1
    exact cos_outer (by simpa only [abs_of_nonneg hθ] using h.1) (by simpa only [abs_of_nonneg hθ] using h.2))
  have loe (x : ℝ) := ray_at_bank hL α (-Real.pi) x (by simpa only [Complex.ofReal_neg,neg_mul] using Complex.exp_neg_pi_mul_I)
  have hie (x : ℝ) := ray_at_bank hL α Real.pi x Complex.exp_pi_mul_I
  rw [lo,hi]
  simp only [loe,hie,integral_neg,neg_sub_neg]
  exact hankel_jump_eq_regularized hL α

end KdVFull.Endpoints
