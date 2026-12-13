module
public import KdV.Estimates.Sobolev
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Set MeasureTheory KdV.Estimates
namespace KdVFull.Rotating

private theorem square_variation {L a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L)
    {g v : ℝ → ℝ} (dg : ∀ x ∈ Icc 0 L, HasDerivAt g (v x) x)
    (cv : ContinuousOn v (Icc 0 L)) :
    |(g b)^2-(g a)^2| ≤ 2*spatialL2 L g*spatialL2 L v := by
  have hL := ha.trans (hab.trans hb)
  have cg : ContinuousOn g (Icc 0 L) := fun x hx => (dg x hx).continuousAt.continuousWithinAt
  have sub : uIcc a b ⊆ Icc 0 L := by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb
  have hint : IntervalIntegrable (fun x => 2*g x*v x) volume a b :=
    ((continuousOn_const.mul (cg.mono sub)).mul (cv.mono sub)).intervalIntegrable
  have diff : (∫ x in a..b, 2*g x*v x) = (g b)^2-(g a)^2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => (g x)^2) _ hint
    intro x hx
    convert (dg x (sub hx)).fun_pow 2 using 1
    ring
  have cg' : ContinuousOn g (uIcc 0 L) := by rwa [uIcc_of_le hL]
  have cv' : ContinuousOn v (uIcc 0 L) := by rwa [uIcc_of_le hL]
  rw [← diff]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  calc
    _ = 2*∫ x in a..b, |g x| * |v x| := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      change |2*g x*v x| = _
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      ring
    _ ≤ 2*∫ x in 0..L, |g x| * |v x| := by
      gcongr
      exact intervalIntegral.integral_mono_interval ha hab hb
        (ae_of_all _ (fun x => mul_nonneg (abs_nonneg (g x)) (abs_nonneg (v x))))
        (cg'.abs.mul cv'.abs).intervalIntegrable
    _ ≤ _ := by linarith only [integral_abs_product_bound hL cg' cv']

/-- Multiplicative trace bound with neither endpoint value prescribed. -/
theorem square_trace {L : ℝ} (hL : 0 < L) {g v : ℝ → ℝ}
    (dg : ∀ x ∈ Icc 0 L, HasDerivAt g (v x) x) (cv : ContinuousOn v (Icc 0 L))
    {e : ℝ} (he : e ∈ Icc 0 L) :
    (g e)^2 ≤ (spatialL2 L g)^2/L + 2*spatialL2 L g*spatialL2 L v := by
  have cg : ContinuousOn g (Icc 0 L) := fun x hx => (dg x hx).continuousAt.continuousWithinAt
  obtain ⟨m,hm,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le) (cg.pow 2)
  have hmean : (g m)^2 ≤ (spatialL2 L g)^2/L := by
    apply (le_div_iff₀ hL).mpr
    rw [spatialL2_sq hL.le]
    have h := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => (g m)^2)
      (g := fun x => (g x)^2) hL.le intervalIntegrable_const
      (uIcc_of_le hL.le ▸ (cg.pow 2)).intervalIntegrable (fun x hx => hmin hx)
    simpa [smul_eq_mul,mul_comm] using h
  rcases le_total m e with hme | hem
  · have H := square_variation hm.1 hme he.2 dg cv
    linarith [le_abs_self ((g e)^2-(g m)^2)]
  · have H := square_variation he.1 hem hm.2 dg cv
    linarith [neg_le_abs ((g m)^2-(g e)^2)]

/-- The multiplicative H² interpolation used for q. M can be any common
upper bound on the L² norms of the value and its two derivatives. -/
theorem gradient_square_interpolation {L M : ℝ} (hL : 0 < L) {g v w : ℝ → ℝ}
    (dg : ∀ x ∈ Icc 0 L, HasDerivAt g (v x) x)
    (dv : ∀ x ∈ Icc 0 L, HasDerivAt v (w x) x) (cw : ContinuousOn w (Icc 0 L))
    (hgM : spatialL2 L g ≤ M) (hvM : spatialL2 L v ≤ M) (hwM : spatialL2 L w ≤ M) :
    (spatialL2 L v)^2 ≤ (2+4*(1/L+2)^2)*spatialL2 L g*M := by
  let U := spatialL2 L g
  let V := spatialL2 L v
  let Z := spatialL2 L w
  let A := 1/L+2
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hZ : 0 ≤ Z := Real.sqrt_nonneg _
  have hM := hU.trans hgM
  have hA : 0 ≤ A := by dsimp [A]; positivity
  change V^2 ≤ (2+4*A^2)*U*M
  by_cases huv : V ≤ U
  · have hab := mul_le_mul huv hvM hV hU
    nlinarith [mul_nonneg hU hM,mul_nonneg (sq_nonneg A) (mul_nonneg hU hM)]
  have huv' := le_of_not_ge huv
  have cv : ContinuousOn v (Icc 0 L) := fun x hx => (dv x hx).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc 0 L) := fun x hx => (dg x hx).continuousAt.continuousWithinAt
  have tr (e) (he : e ∈ Icc 0 L) : |g e*v e| ≤ A*V*Real.sqrt (U*M) := by
    have H₁ := square_trace hL dg cv he
    have H₂ := square_trace hL dv cw he
    change (g e)^2 ≤ U^2/L+2*U*V at H₁
    change (v e)^2 ≤ V^2/L+2*V*Z at H₂
    have hg : (g e)^2 ≤ A*U*V := calc
      _ ≤ _ := H₁
      _ ≤ U*V/L+2*U*V := by rw [sq]; gcongr
      _ = _ := by dsimp [A]; ring
    have hv : (v e)^2 ≤ A*V*M := calc
      _ ≤ _ := H₂
      _ ≤ V*M/L+2*V*M := by rw [sq]; gcongr
      _ = _ := by dsimp [A]; ring
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hU hM)]
    nlinarith only [mul_le_mul hg hv (sq_nonneg _) (by positivity)]
  have cg' : ContinuousOn g (uIcc 0 L) := by rwa [uIcc_of_le hL.le]
  have cv' : ContinuousOn v (uIcc 0 L) := by rwa [uIcc_of_le hL.le]
  have cw' : ContinuousOn w (uIcc 0 L) := by rwa [uIcc_of_le hL.le]
  have ib : (∫ x in 0..L, (v x)^2+g x*w x) = g L*v L-g 0*v 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => g x*v x)
      _ ((cv'.pow 2).add (cg'.mul cw')).intervalIntegrable
    intro x hx
    rw [uIcc_of_le hL.le] at hx
    convert (dg x hx).mul (dv x hx) using 1
    simp [Pi.add_apply,Pi.mul_apply,sq]
  rw [intervalIntegral.integral_add (f := fun x => (v x)^2) (g := fun x => g x*w x)
    (cv'.pow 2).intervalIntegrable (cg'.mul cw').intervalIntegrable,
    ← spatialL2_sq hL.le] at ib
  change V^2+_ = _ at ib
  have hneg : -(U*Z) ≤ ∫ x in 0..L, g x*w x := by
    have h := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun x => g x*w x) hL.le
    simp only [abs_mul] at h
    exact (abs_le.mp (h.trans (integral_abs_product_bound hL.le cg' cw'))).1
  have H : V^2 ≤ 2*A*V*Real.sqrt (U*M)+U*M := by
    linarith only [ib,hneg,tr 0 ⟨le_rfl,hL.le⟩,tr L ⟨hL.le,le_rfl⟩,
      le_abs_self (g L*v L),neg_le_abs (g 0*v 0),mul_le_mul_of_nonneg_left hwM hU]
  have hEq := Real.sq_sqrt (mul_nonneg hU hM)
  nlinarith only [H,sq_nonneg (V-2*A*Real.sqrt (U*M)),
    show A^2*(Real.sqrt (U*M))^2 = A^2*(U*M) by rw [hEq]]

/-- Actual L¹ estimate for q=6(fₓ/f)². No boundary values of h or hₓ are used. -/
theorem q_mass_from_h2 {L M : ℝ} (hL : 0 < L) {h hx hxx f fx : ℝ → ℝ}
    (dh : ∀ x ∈ Icc 0 L, HasDerivAt h (hx x) x)
    (dhx : ∀ x ∈ Icc 0 L, HasDerivAt hx (hxx x) x) (cw : ContinuousOn hxx (Icc 0 L))
    (hf : ∀ x ∈ Icc 0 L, 0 < f x ∧ f x ≤ 2 ∧ hx x = -2*fx x/(f x)^3)
    (cf : ContinuousOn f (Icc 0 L)) (cx : ContinuousOn fx (Icc 0 L))
    (hM : spatialL2 L h ≤ M) (hxM : spatialL2 L hx ≤ M) (hxxM : spatialL2 L hxx ≤ M) :
    (∫ x in 0..L, 6*(fx x/f x)^2) ≤ 24*(2+4*(1/L+2)^2)*M*spatialL2 L h := by
  have bound := gradient_square_interpolation hL dh dhx cw hM hxM hxxM
  have cv : ContinuousOn hx (uIcc 0 L) := by
    rw [uIcc_of_le hL.le]
    exact fun x hz => (dhx x hz).continuousAt.continuousWithinAt
  have cq : ContinuousOn (fun x => 6*(fx x/f x)^2) (uIcc 0 L) := by
    rw [uIcc_of_le hL.le]
    exact continuousOn_const.mul ((cx.div cf (fun x hx' => (hf x hx').1.ne')).pow 2)
  have hi := intervalIntegral.integral_mono_on hL.le cq.intervalIntegrable
    (((cv.pow 2).intervalIntegrable (μ := volume)).const_mul (24:ℝ)) (by
      intro x hx'
      obtain ⟨hp,hu,hd⟩ := hf x hx'
      change 6*(fx x/f x)^2 ≤ 24*(hx x)^2
      have hid : 6*(fx x/f x)^2 = (3/2)*(f x)^4*(hx x)^2 := by rw [hd]; field_simp; ring
      rw [hid]
      have hpow := pow_le_pow_left₀ hp.le hu 4
      exact mul_le_mul_of_nonneg_right (by norm_num at hpow; linarith) (sq_nonneg _))
  simp only [intervalIntegral.integral_const_mul,Pi.pow_apply] at hi
  rw [intervalIntegral.integral_const_mul]
  rw [← spatialL2_sq hL.le hx] at hi
  calc
    _ ≤ 24*(spatialL2 L hx)^2 := by simpa only [Pi.div_apply,Pi.pow_apply] using hi
    _ ≤ 24*((2+4*(1/L+2)^2)*spatialL2 L h*M) :=
      mul_le_mul_of_nonneg_left bound (by norm_num)
    _ = _ := by ring

end KdVFull.Rotating
