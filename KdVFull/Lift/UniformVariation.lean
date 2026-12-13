module
public import KdVFull.Lift.TimeVariation
public import KdVFull.Lift.BackwardGronwall
public import KdVFull.Lift.VelocityBound

@[expose] public section
namespace KdVFull.Lift
open Set MeasureTheory intervalIntegral

/-- Integrate the spatial velocity estimate with only an integrated budget
on k and on the forcing q. The result is uniform on the closed cylinder. -/
theorem uniform_from_velocity {g gt : ℝ → ℝ → ℝ} {k q : ℝ → ℝ} {L T K B : ℝ}
    (hL : 0 ≤ L) (cg : Continuous (Function.uncurry g)) (ct : Continuous (Function.uncurry gt))
    (dt : ∀ s ∈ Icc 0 T, ∀ x ∈ Icc 0 L, HasDerivAt (fun r => g r x) (gt s x) s)
    (ck : Continuous k) (cq : Continuous q)
    (hk : ∀ s ∈ Icc 0 T, 0 ≤ k s) (hq : ∀ s ∈ Icc 0 T, 0 ≤ q s)
    (vk : ∀ s ∈ Icc 0 T, spatialL1 L (gt s) ≤ k s*spatialL1 L (g s)+q s)
    (budgetK : (∫ s in 0..T, k s) ≤ K)
    (budgetB : spatialL1 L (g T) + (∫ s in 0..T, q s) ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    spatialL1 L (g t) ≤ B*Real.exp K := by
  let G := fun s => spatialL1 L (g s)
  have cG : Continuous G := continuous_parametric_intervalIntegral_of_continuous' cg.abs 0 L
  have cU : Continuous (fun s => spatialL1 L (gt s)) :=
    continuous_parametric_intervalIntegral_of_continuous' ct.abs 0 L
  have subbudget (f : ℝ → ℝ) (cf : Continuous f) (hf : ∀ s ∈ Icc 0 T, 0 ≤ f s)
      (r : ℝ) (hr : r ∈ Icc 0 T) : (∫ s in r..T, f s) ≤ ∫ s in 0..T, f s := by
    have h := integral_add_adjacent_intervals (μ := volume) (cf.intervalIntegrable 0 r) (cf.intervalIntegrable r T)
    have h₀ := integral_nonneg (μ := volume) hr.1 (fun x hx => hf x ⟨hx.1,hx.2.trans hr.2⟩)
    linarith only [h,h₀]
  have hzle (r : ℝ) (hr : r ∈ Icc 0 T) : G r ≤ B + ∫ s in r..T, k s*G s := by
    have inc : Icc r T ⊆ Icc 0 T := Icc_subset_Icc_left hr.1
    have h := time_variation hL hr.2 cg ct (fun s hs x hx => dt s (inc hs) x hx)
    change G r ≤ G T + ∫ s in r..T, spatialL1 L (gt s) at h
    have im := integral_mono_on (μ := volume) hr.2 (cU.intervalIntegrable _ _)
      (((ck.mul cG).add cq).intervalIntegrable _ _) (fun s hs => vk s (inc hs))
    simp only [Pi.add_apply,Pi.mul_apply] at im
    rw [integral_add (f := fun u => k u * G u) (g := q)
      ((ck.mul cG).intervalIntegrable _ _) (cq.intervalIntegrable _ _)] at im
    change G T + _ ≤ B at budgetB
    linarith only [h,im,budgetB,subbudget q cq hq r hr]
  have hB : 0 ≤ B := by
    have hT := ht.1.trans ht.2
    exact (add_nonneg (integral_nonneg_of_forall hL (fun x => abs_nonneg (g T x)))
      (integral_nonneg hT hq)).trans budgetB
  have h := backward_gronwall ck cG hk hzle ht
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ((subbudget k ck hk t ht).trans budgetK)) hB)

noncomputable def growthBound (L : ℝ) :=
  (66/L)*Real.sqrt L + (L+2)*(16/L^2+132/L)

noncomputable def coefficientL1 (L : ℝ) :=
  ((Real.sqrt L*(2*L^2+2*L+2))+(1+8*L)*Real.sqrt L+4*(L+2)*Real.sqrt L)*
    Real.exp (growthBound L)

/-- Evaluate the two time budgets with T≤1 and ∫X≤√L ε. Here A=‖a‖₁
and X=‖aₓ‖₁ when this result is applied to the Lax pair. -/
theorem uniform_L1 {g gt : ℝ → ℝ → ℝ} {A X : ℝ → ℝ} {L T e : ℝ}
    (hL : 0 < L) (hT : 0 < T) (short : T ≤ 1) (he : 0 ≤ e) (small : e ≤ 1)
    (cg : Continuous (Function.uncurry g)) (ct : Continuous (Function.uncurry gt))
    (dt : ∀ s ∈ Icc 0 T, ∀ x ∈ Icc 0 L, HasDerivAt (fun r => g r x) (gt s x) s)
    (cA : Continuous A) (cX : Continuous X)
    (pA : ∀ s ∈ Icc 0 T, 0 ≤ A s) (pX : ∀ s ∈ Icc 0 T, 0 ≤ X s)
    (smallA : ∀ s ∈ Icc 0 T, A s ≤ Real.sqrt L*e)
    (smallX : (∫ s in 0..T, X s) ≤ Real.sqrt L*e)
    (term : spatialL1 L (g T) ≤ Real.sqrt L*(2*L^2+2*L+2)*e)
    (vel : ∀ s ∈ Icc 0 T, spatialL1 L (gt s) ≤
      ((66/L)*X s + (L+2)*(16/L^2+132/L))*spatialL1 L (g s) +
        ((1+8*L)*X s+4*(L+2)*A s)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    spatialL1 L (g t) ≤ coefficientL1 L*e := by
  let α := 66/L
  let β := (L+2)*(16/L^2+132/L)
  let γ := 1+8*L
  let δ := 4*(L+2)
  let J := Real.sqrt L
  let k := fun s => α*X s+β
  let q := fun s => γ*X s+δ*A s
  have αp : 0 ≤ α := by dsimp [α]; positivity
  have βp : 0 ≤ β := by dsimp [β]; positivity
  have γp : 0 ≤ γ := by dsimp [γ]; positivity
  have δp : 0 ≤ δ := by dsimp [δ]; positivity
  have Jp : 0 ≤ J := Real.sqrt_nonneg _
  have ck : Continuous k := (continuous_const.mul cX).add continuous_const
  have cq : Continuous q := (continuous_const.mul cX).add (continuous_const.mul cA)
  have ia : (∫ s in 0..T, A s) ≤ J*e := by
    have h := integral_mono_on (μ := volume) hT.le (cA.intervalIntegrable _ _)
      (g := fun _ => J*e) intervalIntegrable_const smallA
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
    exact h.trans ((mul_le_mul_of_nonneg_right short (mul_nonneg Jp he)).trans_eq (one_mul _))
  have ik : (∫ s in 0..T, k s) ≤ growthBound L := by
    dsimp only [k]
    rw [integral_add (f := fun s => α*X s) (g := fun _ => β)
      ((continuous_const.mul cX).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    change _ ≤ α*J+β
    have ix := smallX.trans (show Real.sqrt L*e ≤ J by simpa using mul_le_mul_of_nonneg_left small Jp)
    nlinarith only [mul_le_mul_of_nonneg_left ix αp,mul_le_mul_of_nonneg_right short βp]
  have iq : (∫ s in 0..T, q s) ≤ (γ*J+δ*J)*e := by
    dsimp only [q]
    rw [integral_add (f := fun s => γ*X s) (g := fun s => δ*A s)
      ((continuous_const.mul cX).intervalIntegrable _ _) ((continuous_const.mul cA).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    change (∫ s in 0..T, X s) ≤ J*e at smallX
    nlinarith only [mul_le_mul_of_nonneg_left smallX γp,mul_le_mul_of_nonneg_left ia δp]
  have endpoint : spatialL1 L (g T)+(∫ s in 0..T, q s) ≤
      (J*(2*L^2+2*L+2)+γ*J+δ*J)*e := by
    change spatialL1 L (g T) ≤ J*(2*L^2+2*L+2)*e at term
    linarith only [term,iq]
  have h := uniform_from_velocity hL.le cg ct dt ck cq
    (fun s hs => add_nonneg (mul_nonneg αp (pX s hs)) βp)
    (fun s hs => add_nonneg (mul_nonneg γp (pX s hs)) (mul_nonneg δp (pA s hs))) vel ik endpoint ht
  calc
    _ ≤ _ := h
    _ = _ := by dsimp only [coefficientL1,γ,δ,J]; ring

end KdVFull.Lift
