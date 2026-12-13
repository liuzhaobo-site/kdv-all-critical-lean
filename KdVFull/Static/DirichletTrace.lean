module

public import KdVFull.Static.DirichletBasis

@[expose] public section
noncomputable section
open KdV MeasureTheory Set
open scoped RealInnerProductSpace
namespace KdVFull.Static

/-- The Dirichlet boundary values determine u'(0) linearly from u″,
by integrating u'(x)=u'(0)+∫₀ˣ u″. -/
def leftSlopeCLM {L : ℝ} (hL : 0 ≤ L) : IntervalL2 L →L[ℝ] ℝ :=
  (-L⁻¹) • (rightTraceCLM hL).comp (primitiveCLM hL)

theorem profileSlopeFormula {L : ℝ} (hL : 0 < L) {a u q : IntervalL2 L} {ell : ℝ}
    (P : DirichletEigenProfile a u ell)
    (hq : ∀ᵐ x ∂intervalMeasure L, q x = -(a x+ell)*P.value x) :
    P.slope 0 = leftSlopeCLM hL.le q ∧
      ∀ x : Icc (0:ℝ) L, P.slope x = leftSlopeCLM hL.le q + primitiveProfileCLM hL.le q x := by
  have d : deriv P.slope =ᵐ[intervalMeasure L] ⇑q := by
    filter_upwards [P.equation,hq] with x hx he
    exact hx.deriv.trans he.symm
  have hp (x : Icc (0:ℝ) L) : P.slope x = P.slope 0+primitiveProfileCLM hL.le q x := by
    have hs : uIcc 0 x.val ⊆ uIcc 0 L := by
      rw [uIcc_of_le x.property.1,uIcc_of_le hL.le]
      exact Icc_subset_Icc_right x.property.2
    have H := (P.slopeAC.mono hs).integral_deriv_eq_sub
    have he : (∫ t in 0..x.val, deriv P.slope t) = ∫ t in 0..x.val, q t := by
      simp only [intervalIntegral.integral_of_le x.property.1,integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right x.property.2) d)
    change P.slope x = P.slope 0+integralAt x q
    rw [integralAt_eq]
    linarith
  have h0 : (∫ x in 0..L, P.slope x) = 0 := by
    simpa [P.left,P.right] using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
      (fun x _ => P.derivative x) (P.slopeContinuous.intervalIntegrable 0 L)
  have hsum : (∫ x, P.slope x ∂intervalMeasure L) =
      (∫ x, (P.slope 0 + primitiveCLM hL.le q x) ∂intervalMeasure L) := by
    apply integral_congr_ae
    filter_upwards [primitiveCLM_ae hL.le q,ae_restrict_mem (μ := volume) measurableSet_Ioo] with x he hx
    have H := hp ⟨x,Ioo_subset_Icc_self hx⟩
    change P.slope x = P.slope 0+integralAt ⟨x,Ioo_subset_Icc_self hx⟩ q at H
    rwa [integralAt_eq,← he] at H
  rw [intervalIntegral.integral_of_le hL.le,integral_Ioc_eq_integral_Ioo] at h0
  rw [integral_add (integrable_const _) ((Lp.memLp _).integrable (by norm_num))] at hsum
  have hr : rightTraceCLM hL.le (primitiveCLM hL.le q) =
      ∫ x, primitiveCLM hL.le q x ∂intervalMeasure L := by
    rw [rightTraceCLM,integralAt_eq,intervalIntegral.integral_of_le hL.le,integral_Ioc_eq_integral_Ioo]
  have hvol : (intervalMeasure L).real univ = L := by
    simp [Measure.real,intervalMeasure,Real.volume_Ioo,hL.le]
  rw [integral_const,hvol,smul_eq_mul,← hr,h0] at hsum
  have hleft : P.slope 0 = leftSlopeCLM hL.le q := by
    change P.slope 0 = -L⁻¹*rightTraceCLM hL.le (primitiveCLM hL.le q)
    field_simp
    linarith
  exact ⟨hleft,fun x => by rw [← hleft]; exact hp x⟩

def orderedSecond {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (j : ℕ) : IntervalL2 L :=
  -(orderedValue hL a j • orderedState hL a j) - potentialTimesState hL.le a (orderedGradient hL a j)

theorem orderedSecond_ae {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (j : ℕ) :
    ∀ᵐ x ∂intervalMeasure L, orderedSecond hL a j x =
      -(a x+orderedValue hL a j)*orderedState hL a j x := by
  let e := orderedValue hL a j
  let u := orderedState hL a j
  let d := orderedGradient hL a j
  filter_upwards [Lp.coeFn_sub (-(e • u)) (potentialTimesState hL.le a d),Lp.coeFn_neg (e • u),
    Lp.coeFn_smul e u,potentialTimesState_ae hL.le a d] with x ht hn hs hp
  change (-(e • u) - potentialTimesState hL.le a d : IntervalL2 L) x = -(a x+e)*u x
  have hd : formState hL.le d = u := (orderedGradient_spec hL a j).1
  rw [ht,Pi.sub_apply,hn,Pi.neg_apply,hs,Pi.smul_apply,smul_eq_mul,hp,hd]
  ring

theorem orderedSecond_derivative {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (j : ℕ) :
    HasIntervalWeakDeriv L (orderedGradient hL a j).val (orderedSecond hL a j) := by
  obtain ⟨d,q,hg,hd,hq⟩ := (orderedState_spec hL a j).1
  have he : d = orderedGradient hL a j := formState_injective hL (hg.trans (orderedGradient_spec hL a j).1.symm)
  subst d
  have hq' : q = orderedSecond hL a j := by
    unfold orderedSecond
    rw [hq]
    abel
  rwa [← hq']

theorem orderedLeftSlope_pos {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (j : ℕ) :
    0 < leftSlopeCLM hL.le (orderedSecond hL a j) := by
  obtain ⟨P,hP⟩ := (orderedState_spec hL a j).2.2
  have hq : ∀ᵐ x ∂intervalMeasure L, orderedSecond hL a j x =
      -(a x+orderedValue hL a j)*P.value x := by
    filter_upwards [orderedSecond_ae hL a j,P.represents] with x hx hp
    rwa [← hp]
  rw [(P.derivative 0).deriv,(profileSlopeFormula hL P hq).1] at hP
  exact hP

end KdVFull.Static
