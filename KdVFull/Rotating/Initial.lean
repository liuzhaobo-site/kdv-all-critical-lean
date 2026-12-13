module
public import KdVFull.Rotating.Terminal
public import KdVFull.Rotating.Densities
public import KdVFull.Rotating.Endpoints

@[expose] public section
open Set MeasureTheory
namespace KdVFull.Rotating

/-- The positive b coefficient absorbs the Taylor error in the actual moment. -/
theorem core_le_moment {L κ : ℝ} (hL : 0 ≤ L) {H Hx w f : ℝ → ℝ}
    (hk : 0 ≤ κ) (hc : Continuous H) (cf : Continuous f)
    (hi : IntervalIntegrable (fun x =>
      let h := fun z => 1/(f z)^2-1
      let b := (f x-1/f x)^2/2
      let P := ∫ z in L..x, h z
      H x*(h x-b)+(κ-Hx x*P)*b+κ*w x*P^2) volume 0 L)
    (hs : ∀ x ∈ Icc 0 L, 0 < f x ∧ 0 ≤ w x ∧
      2*|H x| *|f x-1| ≤ κ-Hx x*(∫ z in L..x, 1/(f z)^2-1)) :
    (∫ x in 0..L, H x*((f x-2)^2-1)) ≤ terminalMoment L κ H Hx w f := by
  apply intervalIntegral.integral_mono_on hL
    ((hc.mul (((cf.sub continuous_const).pow 2).sub continuous_const)).intervalIntegrable ..) hi
  intro x hx
  obtain ⟨hp,hw,hab⟩ := hs x hx
  let b := (f x-1/f x)^2/2
  let P := ∫ z in L..x, 1/(f z)^2-1
  let e := (f x-1)*(3*f x+1)/(f x+1)^2
  have he := endpoint_taylor hp
  change (1/(f x)^2-1)-b-((f x-2)^2-1) = -e*b at he
  have hv : H x*e ≤ κ-Hx x*P := calc
    _ ≤ |H x*e| := le_abs_self _
    _ = |H x| * |e| := abs_mul .. 
    _ ≤ |H x| *(2*|f x-1|) := mul_le_mul_of_nonneg_left (cubic_coefficient_bound hp) (abs_nonneg _)
    _ = _ := by ring
    _ ≤ _ := hab
  change H x*((f x-2)^2-1) ≤ H x*((1/(f x)^2-1)-b)+(κ-Hx x*P)*b+κ*w x*P^2
  have hnon : 0 ≤ b := by dsimp [b]; positivity
  nlinarith [mul_le_mul_of_nonneg_right hv hnon, congrArg (fun z : ℝ => H x*z) he,
    mul_nonneg (mul_nonneg hk hw) (sq_nonneg P)]

/-- The nonlocal part of the recovered derivative is bounded uniformly in the
upper spatial limit using the L¹ norm of y. -/
theorem prefix_source_bound {L δ : ℝ} (hδ : 0 ≤ δ) {y f fx : ℝ → ℝ}
    (cy : Continuous y) (cf : Continuous f) (cx : Continuous fx)
    (h : ∀ x ∈ Icc 0 L, |f x| ≤ 2 ∧ |fx x| ≤ δ)
    {z : ℝ} (hz : z ∈ Icc 0 L) :
    |∫ x in 0..z, y x*f x*fx x| ≤ (2*δ)*(∫ x in 0..L, |y x|) := by
  have hseg : Icc 0 z ⊆ Icc 0 L := Icc_subset_Icc_right hz.2
  refine (intervalIntegral.abs_integral_le_integral_abs hz.1).trans ?_
  calc
    _ ≤ ∫ x in 0..z, (2*δ)*|y x| := by
      apply intervalIntegral.integral_mono_on hz.1 (((cy.mul cf).mul cx).abs.intervalIntegrable ..)
        ((cy.abs.intervalIntegrable ..).const_mul (2*δ))
      intro x hx
      obtain ⟨hf,hd⟩ := h x (hseg hx)
      change |y x*f x*fx x| ≤ (2*δ)*|y x|
      simp only [abs_mul]
      calc
        _ ≤ |y x| *2*δ := by gcongr
        _ = _ := by ring
    _ = _ := intervalIntegral.integral_const_mul ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl
      hz.1 hz.2 (Filter.Eventually.of_forall (fun x => abs_nonneg (y x)))
      (cy.abs.intervalIntegrable ..)) (by positivity)

/-- Quantitative lower bound after projection, including the zero-mean phase.
There is no sign assumption on θ(x); only its integral has to be nonnegative. -/
theorem recovered_lower {L M δ : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) {θ y f fx : ℝ → ℝ}
    (cθ : Continuous θ) (cy : Continuous y) (cf : Continuous f) (cx : Continuous fx)
    (hm : 0 ≤ ∫ x in 0..L, θ x)
    (hs : ∀ x ∈ Icc 0 L, |θ x| ≤ M ∧ |f x-1| ≤ δ ∧ |f x| ≤ 2 ∧ |fx x| ≤ δ) :
    (1/3)*(∫ x in 0..L, θ x*y x) - (M/3+4*M*L/3)*δ*(∫ x in 0..L, |y x|) ≤
      ∫ x in 0..L, θ x*(2*(fx 0)^2+y x*(1-(f x-1)^2)/3 -
      (2/3)*(∫ z in 0..x, y z*f z*fx z)) := by
  let I := fun x => ∫ z in 0..x, y z*f z*fx z
  let Y := ∫ x in 0..L, |y x|
  have cF := (cy.mul cf).mul cx
  have cI : Continuous I := continuous_iff_continuousAt.mpr (fun x =>
    (intervalIntegral.integral_hasDerivAt_right (cF.intervalIntegrable 0 x)
      cF.stronglyMeasurable.stronglyMeasurableAtFilter cF.continuousAt).continuousAt)
  have hmain (x) (hx : x ∈ Icc 0 L) :
      (2*(fx 0)^2*θ x+(1/3)*(θ x*y x)) - ((M*δ/3)*|y x|+(4*M*δ/3)*Y) ≤
      θ x*(2*(fx 0)^2+y x*(1-(f x-1)^2)/3-(2/3)*I x) := by
    obtain ⟨hθ,hf,_,_⟩ := hs x hx
    have hsquare : (f x-1)^2 ≤ δ := by
      have hsq := mul_self_le_mul_self (abs_nonneg _) hf
      nlinarith [sq_abs (f x-1),mul_nonneg hd (sub_nonneg.mpr hd')]
    have hpre : |I x| ≤ (2*δ)*Y := prefix_source_bound hd cy cf cx (fun z hz => (hs z hz).2.2) hx
    have he₁ : θ x*y x*(f x-1)^2 ≤ M*|y x| *δ := calc
      _ ≤ |θ x*y x*(f x-1)^2| := le_abs_self _
      _ ≤ _ := by simp only [abs_mul,abs_pow,sq_abs]; gcongr
    have he₂ : θ x*I x ≤ M*((2*δ)*Y) := calc
      _ ≤ |θ x*I x| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul hθ hpre (abs_nonneg _) hM
    linarith only [he₁,he₂]
  have iA := (cθ.intervalIntegrable (μ := volume) 0 L).const_mul (2*(fx 0)^2)
  have iB := ((cθ.mul cy).intervalIntegrable (μ := volume) 0 L).const_mul (1/3:ℝ)
  have iC := (cy.abs.intervalIntegrable (μ := volume) 0 L).const_mul (M*δ/3)
  have iD : IntervalIntegrable (fun _ : ℝ => 4*M*δ/3*Y) volume 0 L := intervalIntegrable_const
  have cR : Continuous (fun x => θ x*(2*(fx 0)^2+y x*(1-(f x-1)^2)/3-(2/3)*I x)) :=
    cθ.mul ((continuous_const.add ((cy.mul (continuous_const.sub ((cf.sub continuous_const).pow 2))).div_const 3)).sub
      (continuous_const.mul cI))
  have h := intervalIntegral.integral_mono_on hL ((iA.add iB).sub (iC.add iD)) (cR.intervalIntegrable ..) hmain
  rw [intervalIntegral.integral_sub (iA.add iB) (iC.add iD),intervalIntegral.integral_add iA iB,
    intervalIntegral.integral_add iC iD] at h
  simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    Pi.mul_apply] at h
  dsimp [Y,I] at h
  linarith only [h,mul_nonneg (show 0 ≤ 2*(fx 0)^2 by positivity) hm]

/-- The full L¹ perturbative lower bound on the paper's moment at an arbitrary
smooth time slice. All spatial estimates and boundary conditions are explicit. -/
theorem slice_moment_lower {L M δ κ : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hk : 0 ≤ κ)
    {θ θ₁ H Hx w y f fx fxx : ℝ → ℝ}
    (cθ : Continuous θ) (cH : Continuous H) (cy : Continuous y) (cf : Continuous f)
    (cx : Continuous fx) (cxx : ContinuousOn fxx (uIcc 0 L))
    (dh : ∀ x ∈ uIcc 0 L, HasDerivAt θ (θ₁ x) x)
    (dh₁ : ∀ x ∈ uIcc 0 L, HasDerivAt θ₁ (H x) x)
    (df : ∀ x ∈ uIcc 0 L, HasDerivAt f (fx x) x)
    (dfx : ∀ x ∈ uIcc 0 L, HasDerivAt fx (fxx x) x)
    (hode : ∀ x ∈ uIcc 0 L, fxx x = -y x*f x/6)
    (ha : θ 0 = 0) (hb : θ L = 0) (hc₁ : θ₁ 0 = 0) (hd₁ : θ₁ L = 0)
    (hm : 0 ≤ ∫ x in 0..L, θ x)
    (hs : ∀ x ∈ Icc 0 L, |θ x| ≤ M ∧ |f x-1| ≤ δ ∧ |f x| ≤ 2 ∧ |fx x| ≤ δ)
    (hip : ∀ x ∈ Icc 0 L, 0 < f x ∧ 0 ≤ w x ∧
      2*|H x| * |f x-1| ≤ κ-Hx x*(∫ z in L..x, 1/(f z)^2-1))
    (hi : IntervalIntegrable (fun x =>
      let h := fun z => 1/(f z)^2-1
      let b := (f x-1/f x)^2/2
      let P := ∫ z in L..x, h z
      H x*(h x-b)+(κ-Hx x*P)*b+κ*w x*P^2) volume 0 L) :
    (1/3)*(∫ x in 0..L, θ x*y x) - (M/3+4*M*L/3)*δ*(∫ x in 0..L, |y x|) ≤
    terminalMoment L κ H Hx w f := by
  have h := recovered_lower hL hM hd hd' cθ cy cf cx hm hs
  rw [← projected_recovery dh dh₁ df dfx hode cH.continuousOn cxx
    ((cy.mul cf).mul cx) ha hb hc₁ hd₁] at h
  exact h.trans (core_le_moment hL hk cH cf hi hip)

end KdVFull.Rotating
