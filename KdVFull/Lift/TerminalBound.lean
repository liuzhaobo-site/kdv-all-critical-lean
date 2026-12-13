module
public import KdV.Estimates.Sobolev
public import KdV.Estimates.Taylor

@[expose] public section

/-! Section 4. A spatial estimate at the anchored terminal time. All norms
are integrals of the actual profiles and their derivative witnesses. -/
namespace KdVFull.Lift

open Set MeasureTheory intervalIntegral KdV.Estimates

noncomputable def spatialH2 (L : ℝ) (g gx gxx : ℝ → ℝ) : ℝ :=
  Real.sqrt ((spatialL2 L g)^2 + (spatialL2 L gx)^2 + (spatialL2 L gxx)^2)

private theorem norm_le_pointwise {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    {g : ℝ → ℝ} (cg : ContinuousOn g (Icc 0 L))
    (bound : ∀ x ∈ Icc 0 L, |g x| ≤ B) :
    spatialL2 L g ≤ Real.sqrt L * B := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hB)
  rw [spatialL2_sq hL,mul_pow,Real.sq_sqrt hL]
  have h := integral_mono_on (μ := volume) (f := fun x => (g x)^2)
    (g := fun _ => B^2) hL ((uIcc_of_le hL ▸ cg).pow 2).intervalIntegrable
    intervalIntegrable_const (fun x hx => by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (g x)) hB).mpr (bound x hx))
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using h

private theorem squares_le_square_sum {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    u^2+v^2+w^2 ≤ (u+v+w)^2 := by
  nlinarith only [mul_nonneg hu hv, mul_nonneg hu hw, mul_nonneg hv hw]

theorem valueL2_le_H2 (L : ℝ) (g v w : ℝ → ℝ) :
    spatialL2 L g ≤ spatialH2 L g v w := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  change (spatialL2 L g)^2 ≤ (spatialH2 L g v w)^2
  rw [spatialH2,Real.sq_sqrt (by positivity)]
  linarith only [sq_nonneg (spatialL2 L v),sq_nonneg (spatialL2 L w)]

theorem H2_of_pointwise {L : ℝ} (hL : 0 < L) {a g v w : ℝ → ℝ} {M V : ℝ}
    (ca : ContinuousOn a (Icc 0 L)) (cg : ContinuousOn g (Icc 0 L)) (cv : ContinuousOn v (Icc 0 L))
    (hm : ∀ x ∈ Icc 0 L, |g x| ≤ M) (hv : ∀ x ∈ Icc 0 L, |v x| ≤ V) (hM : M ≤ 1)
    (hw : ∀ x ∈ Icc 0 L, w x = -a x*(1+g x)) :
    spatialH2 L g v w ≤ Real.sqrt L*(M+V)+2*spatialL2 L a := by
  have z : 0 ∈ Icc (0:ℝ) L := ⟨le_rfl,hL.le⟩
  have ng := norm_le_pointwise hL.le ((abs_nonneg _).trans (hm 0 z)) cg hm
  have nv := norm_le_pointwise hL.le ((abs_nonneg _).trans (hv 0 z)) cv hv
  have cw : ContinuousOn w (Icc 0 L) := (ca.neg.mul (continuousOn_const.add cg)).congr hw
  have nw : spatialL2 L w ≤ 2*spatialL2 L a := by
    apply le_of_sq_le_sq (b := 2*spatialL2 L a) _ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    rw [spatialL2_sq hL.le,mul_pow,spatialL2_sq hL.le,← intervalIntegral.integral_const_mul]
    apply integral_mono_on hL.le ((uIcc_of_le hL.le ▸ cw).pow 2).intervalIntegrable
      (continuousOn_const.mul ((uIcc_of_le hL.le ▸ ca).pow 2)).intervalIntegrable
    intro x hx
    simp only [Pi.mul_apply]
    have h : |1+g x| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hm x hx,hM])
    have hb : |w x| ≤ 2*|a x| := by
      rw [hw x hx,abs_mul,abs_neg,mul_comm]
      exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
    simpa only [sq_abs,mul_pow] using
      (sq_le_sq₀ (abs_nonneg (w x)) (by positivity : 0 ≤ 2*|a x|)).mpr hb
  have sum : spatialH2 L g v w ≤ spatialL2 L g + spatialL2 L v + spatialL2 L w := by
    apply le_of_sq_le_sq (b := spatialL2 L g + spatialL2 L v + spatialL2 L w) _
      (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    rw [spatialH2,Real.sq_sqrt (by positivity)]
    exact squares_le_square_sum (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  linarith only [ng,nv,nw,sum]

/-- For a terminal slice `g=f-1`, absorbing the potential gives a bound
linear in the terminal potential, uniformly over the whole interval. -/
theorem terminal_H2 {L : ℝ} (hL : 0 < L) {a g v w : ℝ → ℝ}
    (ca : ContinuousOn a (Icc 0 L))
    (dg : ∀ x ∈ Icc 0 L, HasDerivAt g (v x) x)
    (dv : ∀ x ∈ Icc 0 L, HasDerivAt v (w x) x)
    (hw : ∀ x ∈ Icc 0 L, w x = -a x * (1+g x))
    (g₀ : g 0 = 0) (v₀ : v 0 = 0)
    (hsmall : L * Real.sqrt L * spatialL2 L a ≤ 1/2) :
    spatialH2 L g v w ≤ (2*L^2+2*L+2) * spatialL2 L a := by
  let A := spatialL2 L a
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have cg : ContinuousOn g (Icc 0 L) := fun x hx => (dg x hx).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (Icc 0 L) := fun x hx => (dv x hx).continuousAt.continuousWithinAt
  have cw : ContinuousOn w (Icc 0 L) :=
    (ca.neg.mul (continuousOn_const.add cg)).congr hw
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) cg.abs
  let M := |g r|
  have hM : 0 ≤ M := abs_nonneg _
  have maj : ∀ x ∈ Icc 0 L, |w x| ≤ (1+M)*|a x| := by
    intro x hx
    rw [hw x hx,abs_mul,abs_neg,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (abs_add_le _ _).trans (by simpa using add_le_add_left (hmax hx) 1)
  have curv : (∫ x in 0..L, |w x|) ≤ (1+M)*(Real.sqrt L*A) := by
    calc
      _ ≤ ∫ x in 0..L, (1+M)*|a x| := integral_mono_on hL.le
        (uIcc_of_le hL.le ▸ cw.abs).intervalIntegrable
        (continuousOn_const.mul (uIcc_of_le hL.le ▸ ca.abs)).intervalIntegrable maj
      _ = _ * ∫ x in 0..L, |a x| := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (integral_abs_bound hL.le (uIcc_of_le hL.le ▸ ca)) (by linarith)
  have point (x : ℝ) (hx : x ∈ Icc 0 L) : |g x| ≤ L * ∫ s in 0..L, |w s| := by
    simpa [g₀,v₀] using taylor_left_bound hL.le dg dv cw hx
  have maxle : M ≤ 1 := by
    have h := (point r hr).trans (mul_le_mul_of_nonneg_left curv hL.le)
    change M ≤ _ at h
    change L * Real.sqrt L * A ≤ 1/2 at hsmall
    nlinarith only [h, mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 1+M by linarith)]
  have ic : (∫ x in 0..L, |w x|) ≤ 2*(Real.sqrt L*A) :=
    curv.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (Real.sqrt_nonneg _) hA))
  have zg : spatialL2 L g ≤ 2*L^2*A := by
    have hz := norm_le_pointwise hL.le (show 0 ≤ L*(2*(Real.sqrt L*A)) by positivity) cg
      (fun x hx => (point x hx).trans (mul_le_mul_of_nonneg_left ic hL.le))
    nlinarith only [hz, show (Real.sqrt L)^2 = L from Real.sq_sqrt hL.le,
      congrArg (fun u : ℝ => 2*L*A*u) (Real.sq_sqrt hL.le)]
  have zv : spatialL2 L v ≤ 2*L*A := by
    have vx (x : ℝ) (hx : x ∈ Icc 0 L) : |v x| ≤ 2*(Real.sqrt L*A) := by
      have sub : uIcc 0 x ⊆ Icc 0 L := by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2
      have h := integral_eq_sub_of_hasDerivAt (fun s hs => dv s (sub hs))
        (cw.mono sub).intervalIntegrable
      rw [v₀,sub_zero] at h
      rw [← h]
      exact (abs_integral_le_integral_abs hx.1).trans ((integral_mono_interval le_rfl hx.1 hx.2
        (ae_of_all _ (fun s => abs_nonneg (w s))) (uIcc_of_le hL.le ▸ cw.abs).intervalIntegrable).trans ic)
    have hz := norm_le_pointwise hL.le (show 0 ≤ 2*(Real.sqrt L*A) by positivity) cv vx
    nlinarith only [hz,congrArg (fun u : ℝ => 2*A*u) (Real.sq_sqrt hL.le)]
  have zw : spatialL2 L w ≤ 2*A := by
    apply le_of_sq_le_sq _ (by positivity)
    change (spatialL2 L w)^2 ≤ (2*spatialL2 L a)^2
    rw [spatialL2_sq hL.le,mul_pow,spatialL2_sq hL.le,← intervalIntegral.integral_const_mul]
    apply integral_mono_on hL.le ((uIcc_of_le hL.le ▸ cw).pow 2).intervalIntegrable
      (continuousOn_const.mul ((uIcc_of_le hL.le ▸ ca).pow 2)).intervalIntegrable
    intro x hx
    have h := (maj x hx).trans (mul_le_mul_of_nonneg_right (show 1+M ≤ 2 by linarith) (abs_nonneg _))
    simp only [Pi.mul_apply]
    simpa only [sq_abs,mul_pow] using
      (sq_le_sq₀ (abs_nonneg (w x)) (by positivity : 0 ≤ 2*|a x|)).mpr h
  have hsum : spatialH2 L g v w ≤ spatialL2 L g + spatialL2 L v + spatialL2 L w := by
    apply le_of_sq_le_sq (b := spatialL2 L g + spatialL2 L v + spatialL2 L w) _
      (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    rw [spatialH2,Real.sq_sqrt (by positivity)]
    exact squares_le_square_sum (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  change _ ≤ (2*L^2+2*L+2)*A
  linarith only [hsum,zg,zv,zw]

end KdVFull.Lift
