module

public import KdVFull.Static.DirichletEigenpairs
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
open KdV Set MeasureTheory
open scoped RealInnerProductSpace
namespace KdVFull.Static

private theorem energyCoefficient (b u p : ℝ) :
    2*(1-b)*u*p ≤ |1-b| * (u*u+p*p) := by
  calc
    _ ≤ |2*(1-b)*u*p| := le_abs_self _
    _ = |1-b| * (2 * |u| * |p|) := by rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (|u|-|p|),sq_abs u,sq_abs p])
      (abs_nonneg _)

/-- Uniqueness for the rough-coefficient second-order IVP. Smoothness of the
potential is unnecessary: the integrating factor uses an L¹ coefficient. -/
theorem dirichletInitialValueUnique {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (ell : ℝ)
    {u p : ℝ → ℝ} (hu : AbsolutelyContinuousOnInterval u 0 L)
    (hp : AbsolutelyContinuousOnInterval p 0 L) (u0 : u 0 = 0) (p0 : p 0 = 0)
    (h1 : ∀ᵐ x ∂intervalMeasure L, HasDerivAt u (p x) x)
    (h2 : ∀ᵐ x ∂intervalMeasure L, HasDerivAt p (-(a x+ell)*u x) x) :
    ∀ x ∈ Icc 0 L, u x = 0 ∧ p x = 0 := by
  let b := fun x : ℝ => -|1-(a x+ell)|
  have hb : IntervalIntegrable b volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
    have ha : Integrable (⇑a) (intervalMeasure L) := (Lp.memLp a).integrable (by norm_num)
    exact ((integrable_const (μ := intervalMeasure L) 1).sub (ha.add (integrable_const ell))).abs.neg
  let B := fun x : ℝ => ∫ t in 0..x, b t
  have hB : AbsolutelyContinuousOnInterval B 0 L := hb.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have dB : ∀ᵐ x ∂intervalMeasure L, HasDerivAt B (b x) x := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hb.ae_hasDerivAt_integral] with x hx hi
    exact hx (by rw [uIcc_of_le hL.le]; exact Ioo_subset_Icc_self hi) 0 (by simp)
  have expB : AbsolutelyContinuousOnInterval (fun x => Real.exp (B x)) 0 L := by
    have hc := isCompact_uIcc.image_of_continuousOn hB.continuousOn
    obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
      ((Real.contDiff_exp : ContDiff ℝ 1 Real.exp).locallyLipschitz.locallyLipschitzOn)
    exact hK.comp_absolutelyContinuousOnInterval (mapsTo_image B _) hB
  let F := fun x => (u x*u x+p x*p x)*Real.exp (B x)
  have hac : AbsolutelyContinuousOnInterval F 0 L := ((hu.fun_mul hu).add (hp.fun_mul hp)).fun_mul expB
  have hd : deriv F ≤ᵐ[intervalMeasure L] (0 : ℝ → ℝ) := by
    filter_upwards [h1,h2,dB] with x hux hpx hbx
    have h := (((hux.mul hux).add (hpx.mul hpx)).mul hbx.exp).deriv
    change deriv F x = _ at h
    rw [h]
    change _ ≤ (0:ℝ)
    simp only [Pi.add_apply,Pi.mul_apply]
    have H := mul_le_mul_of_nonneg_right (energyCoefficient (a x+ell) (u x) (p x))
      (Real.exp_pos (B x)).le
    dsimp only [b]
    linarith only [H]
  intro x hx
  have sub : uIcc 0 x ⊆ uIcc 0 L := by rw [uIcc_of_le hx.1,uIcc_of_le hL.le]; exact Icc_subset_Icc_right hx.2
  have he := (hac.mono sub).integral_deriv_eq_sub
  have hle : (∫ t in 0..x, deriv F t) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hx.1,integral_Ioc_eq_integral_Ioo]
    apply integral_nonpos_of_ae
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2) hd
  have hz : F 0 = 0 := by simp [F,u0,p0]
  rw [he,hz,sub_zero] at hle
  have hn := nonpos_of_mul_nonpos_left (show (u x*u x+p x*p x)*Real.exp (B x) ≤ 0 from hle)
    (Real.exp_pos _)
  constructor <;> nlinarith [sq_nonneg (u x),sq_nonneg (p x)]

/-- A C¹ representative whose slope is absolutely continuous and which
satisfies the eigenvalue equation almost everywhere on the interval. -/
structure DirichletEigenProfile {L : ℝ} (a u : IntervalL2 L) (ell : ℝ) where
  value : ℝ → ℝ
  slope : ℝ → ℝ
  represents : ⇑u =ᵐ[intervalMeasure L] value
  valueAC : AbsolutelyContinuousOnInterval value 0 L
  slopeAC : AbsolutelyContinuousOnInterval slope 0 L
  slopeContinuous : Continuous slope
  derivative : ∀ x, HasDerivAt value (slope x) x
  equation : ∀ᵐ x ∂intervalMeasure L, HasDerivAt slope (-(a x+ell)*value x) x
  left : value 0 = 0
  right : value L = 0

theorem existsDirichletEigenProfile {L : ℝ} (hL : 0 < L) (a u : IntervalL2 L) (ell : ℝ)
    (h : dirichletOperatorGraph hL.le a u (ell • u)) : Nonempty (DirichletEigenProfile a u ell) := by
  obtain ⟨d,q,rfl,hq,hload⟩ := h
  obtain ⟨c,hc⟩ := (weakDeriv_iff_primitive hL (Lp.memLp d.val) (Lp.memLp q)).mp hq
  let Q := weakPrimitive c q
  have hQ : AbsolutelyContinuousOnInterval Q 0 L := weakPrimitive_ac hL (Lp.memLp q) c
  have hQc : ContinuousOn Q (Icc 0 L) := by simpa [uIcc_of_le hL.le] using hQ.continuousOn
  let p := fun t : ℝ => Q (projIcc 0 L hL.le t)
  have cp : Continuous p := (continuousOn_iff_continuous_domRestrict.mp hQc).comp continuous_projIcc
  have he (x : ℝ) (hx : x ∈ Icc 0 L) : p x = Q x := by
    change Q (projIcc 0 L hL.le x) = Q x
    rw [projIcc_of_mem hL.le hx]
  have hp : AbsolutelyContinuousOnInterval p 0 L := hQ.congr (by
    rw [uIcc_of_le hL.le]
    exact fun x hx => (he x hx).symm)
  have hp' : ⇑d.val =ᵐ[intervalMeasure L] p := by
    filter_upwards [hc,ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hi
    exact hx.trans (he x (Ioo_subset_Icc_self hi)).symm
  let U := fun t : ℝ => ∫ x in 0..t, p x
  have hI (t : ℝ) (ht : t ∈ Icc 0 L) : (∫ x in 0..t, d.val x) = U t := by
    simp only [U,intervalIntegral.integral_of_le ht.1,integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hp')
  have hU : ⇑(formState hL.le d) =ᵐ[intervalMeasure L] U := by
    filter_upwards [(formState_dirichlet d).1,ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hi
    exact hx.trans (hI x (Ioo_subset_Icc_self hi))
  have hint : IntervalIntegrable (⇑q) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
    exact (Lp.memLp q).integrable (by norm_num)
  have hder : ∀ᵐ x ∂intervalMeasure L, HasDerivAt p (q x) x := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hint.ae_hasDerivAt_integral] with x hx hi
    have hq' : HasDerivAt Q (q x) x := (hx (by rw [uIcc_of_le hL.le]; exact Ioo_subset_Icc_self hi)
      0 (by simp)).const_add c
    exact hq'.congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hi)
      (fun y hy => he y (Ioo_subset_Icc_self hy)))
  refine ⟨⟨U,p,hU,(cp.intervalIntegrable 0 L).absolutelyContinuousOnInterval_intervalIntegral (by simp),
    hp,cp,(fun t => intervalIntegral.integral_hasDerivAt_right (cp.intervalIntegrable 0 t)
      cp.aestronglyMeasurable.stronglyMeasurableAtFilter cp.continuousAt),?_,
    (by simp [U]),(hI L ⟨hL.le,le_rfl⟩).symm.trans (formState_dirichlet d).2⟩⟩
  have hsm := Lp.coeFn_smul ell (formState hL.le d)
  rw [hload] at hsm
  filter_upwards [hder,hU,hsm,Lp.coeFn_sub (-q) (potentialTimesState hL.le a d),Lp.coeFn_neg q,
    potentialTimesState_ae hL.le a d] with x hd hu hs hsub hn hpot
  change (-q-potentialTimesState hL.le a d : IntervalL2 L) x = ell * formState hL.le d x at hs
  rw [hsub,Pi.sub_apply,hn,Pi.neg_apply,hpot,hu] at hs
  convert hd using 1
  linarith

theorem DirichletEigenProfile.slope_ne_zero {L : ℝ} (hL : 0 < L) {a u : IntervalL2 L} {ell : ℝ}
    (P : DirichletEigenProfile a u ell) (hu : u ≠ 0) : P.slope 0 ≠ 0 := by
  intro hz
  have h := dirichletInitialValueUnique hL a ell P.valueAC P.slopeAC P.left hz
    (.of_forall P.derivative) P.equation
  apply hu
  apply Lp.ext
  filter_upwards [P.represents,Lp.coeFn_zero (E := ℝ) 2 (intervalMeasure L),
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hp h0 hx
  exact hp.trans ((h x (Ioo_subset_Icc_self hx)).1.trans h0.symm)

/-- Each genuine Dirichlet eigenspace is one dimensional whenever it
contains a nonzero state. The multiple is fixed by the left boundary slope. -/
theorem dirichletEigenfunctions_collinear {L : ℝ} (hL : 0 < L) (a u v : IntervalL2 L) (ell : ℝ)
    (hu : u ≠ 0) (hgu : dirichletOperatorGraph hL.le a u (ell • u))
    (hgv : dirichletOperatorGraph hL.le a v (ell • v)) : ∃ c : ℝ, v = c • u := by
  obtain ⟨U⟩ := existsDirichletEigenProfile hL a u ell hgu
  obtain ⟨V⟩ := existsDirichletEigenProfile hL a v ell hgv
  let c := V.slope 0 / U.slope 0
  let w := fun x => V.value x - c*U.value x
  let s := fun x => V.slope x - c*U.slope x
  have w0 : w 0 = 0 := by simp [w,V.left,U.left]
  have s0 : s 0 = 0 := by simp [s,c,div_mul_cancel₀ _ (U.slope_ne_zero hL hu)]
  have h1 (x : ℝ) : HasDerivAt w (s x) x := (V.derivative x).sub ((U.derivative x).const_mul c)
  have h2 : ∀ᵐ x ∂intervalMeasure L, HasDerivAt s (-(a x+ell)*w x) x := by
    filter_upwards [V.equation,U.equation] with x hv hx
    convert hv.sub (hx.const_mul c) using 1
    dsimp [w]
    ring
  have H := dirichletInitialValueUnique hL a ell (V.valueAC.sub (U.valueAC.const_mul c))
    (V.slopeAC.sub (U.slopeAC.const_mul c)) w0 s0 (.of_forall h1) h2
  refine ⟨c,Lp.ext ?_⟩
  filter_upwards [V.represents,U.represents,Lp.coeFn_smul c u,ae_restrict_mem (μ := volume) measurableSet_Ioo]
    with x hv hu' hc hi
  rw [hc,Pi.smul_apply,smul_eq_mul,hv,hu']
  exact sub_eq_zero.mp (H x (Ioo_subset_Icc_self hi)).1

def DirichletEigenProfile.scale {L : ℝ} {a u : IntervalL2 L} {ell : ℝ}
    (P : DirichletEigenProfile a u ell) (c : ℝ) : DirichletEigenProfile a (c • u) ell where
  value := fun x => c*P.value x
  slope := fun x => c*P.slope x
  represents := by
    filter_upwards [Lp.coeFn_smul c u,P.represents] with x h hx
    rw [h,Pi.smul_apply,smul_eq_mul,hx]
  valueAC := P.valueAC.const_mul c
  slopeAC := P.slopeAC.const_mul c
  slopeContinuous := continuous_const.mul P.slopeContinuous
  derivative x := (P.derivative x).const_mul c
  equation := by
    filter_upwards [P.equation] with x hx
    convert hx.const_mul c using 1
    ring
  left := by rw [P.left,mul_zero]
  right := by rw [P.right,mul_zero]

private theorem dirichletEigen_smul {L : ℝ} (hL : 0 < L) {a u : IntervalL2 L} {ell : ℝ}
    (hu : u ≠ 0) (hgu : dirichletOperatorGraph hL.le a u (ell • u)) {c : ℝ} (hc : c ≠ 0) :
    dirichletOperatorGraph hL.le a (c • u) (ell • (c • u)) := by
  obtain ⟨h0,hR⟩ := (dirichletEigen_iff hL a u hu ell).mp hgu
  refine (dirichletEigen_iff hL a _ (smul_ne_zero hc hu) ell).mpr ⟨h0,?_⟩
  rw [map_smul,hR,smul_comm]

/-- The normalization used in the paper exists uniquely as an L² state at
every actual differential eigenvalue. The sign uses the literal derivative at 0. -/
theorem dirichletEigenfunction_normalizedUnique {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (ell : ℝ)
    (heig : ∃ u : IntervalL2 L, u ≠ 0 ∧ dirichletOperatorGraph hL.le a u (ell • u)) :
    ∃! z : IntervalL2 L, dirichletOperatorGraph hL.le a z (ell • z) ∧ ‖z‖ = 1 ∧
      ∃ P : DirichletEigenProfile a z ell, 0 < deriv P.value 0 := by
  obtain ⟨u,hu,hgu⟩ := heig
  obtain ⟨U⟩ := existsDirichletEigenProfile hL a u ell hgu
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hs := U.slope_ne_zero hL hu
  obtain ⟨c,hc,hnc,hsc⟩ : ∃ c : ℝ, c ≠ 0 ∧ |c| * ‖u‖ = 1 ∧ 0 < c*U.slope 0 := by
    rcases lt_or_gt_of_ne hs with h|h
    · exact ⟨-‖u‖⁻¹,neg_ne_zero.mpr (inv_ne_zero hn.ne'),
        by rw [abs_neg,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne'],
        mul_pos_of_neg_of_neg (neg_lt_zero.mpr (inv_pos.mpr hn)) h⟩
    · exact ⟨‖u‖⁻¹,inv_ne_zero hn.ne',by rw [abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne'],
        mul_pos (inv_pos.mpr hn) h⟩
  let z := c • u
  let P := U.scale c
  have hg := dirichletEigen_smul hL hu hgu hc
  have hz : ‖z‖ = 1 := by simpa only [z,norm_smul,Real.norm_eq_abs] using hnc
  have hsp : 0 < deriv P.value 0 := (P.derivative 0).deriv.symm ▸ hsc
  refine ⟨z,⟨hg,hz,P,hsp⟩,?_⟩
  rintro v ⟨hgv,hv,V,hsv⟩
  obtain ⟨r,hr⟩ := dirichletEigenfunctions_collinear hL a z v ell (smul_ne_zero hc hu) hg hgv
  have hrn : |r| = 1 := by simpa only [hr,norm_smul,Real.norm_eq_abs,hz,mul_one] using hv
  have hae : ⇑(r • z) =ᵐ[intervalMeasure L] V.value :=
    (Filter.EventuallyEq.of_eq (congrArg (fun t : IntervalL2 L => (⇑t : ℝ → ℝ)) hr.symm)).trans V.represents
  let Z := P.scale r
  have heq := interval_trace_unique hL (hae.symm.trans Z.represents)
    (V.valueAC.continuousOn.mono (by rw [uIcc_of_le hL.le]))
    (Z.valueAC.continuousOn.mono (by rw [uIcc_of_le hL.le]))
  have hzero : (0:ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
  have hD := derivWithin_congr heq (heq hzero)
  rw [(V.derivative 0).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL 0 hzero),
    (Z.derivative 0).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL 0 hzero)] at hD
  rw [(V.derivative 0).deriv] at hsv
  rw [(P.derivative 0).deriv] at hsp
  change V.slope 0 = r * P.slope 0 at hD
  have hrpos : 0 < r := pos_of_mul_pos_left (hD ▸ hsv) hsp.le
  rw [abs_of_pos hrpos] at hrn
  rw [hr,hrn,one_smul]

end KdVFull.Static
