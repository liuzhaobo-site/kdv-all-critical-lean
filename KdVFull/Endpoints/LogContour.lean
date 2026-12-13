module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology
namespace KdVFull.Endpoints

/-- Deform a Banach-valued improper logarithmic ray integral across a
horizontal strip. The two vertical contours vanish by uniform decay. -/
theorem logarithmicRay_deformation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (F : ℂ → E) (a b : ℝ) (hF : ∀ z : ℂ, z.im ∈ uIcc a b → DifferentiableAt ℂ F z)
    (major : ℝ → ℝ) (hm : Integrable major)
    (lo : Tendsto major atBot (𝓝 0)) (hi : Tendsto major atTop (𝓝 0))
    (bound : ∀ x t : ℝ, t∈uIcc a b → ‖F ((x:ℂ)+(t:ℂ)*I)‖≤major x) :
    ∫ x : ℝ, F ((x:ℂ)+(a:ℂ)*I) = ∫ x : ℝ, F ((x:ℂ)+(b:ℂ)*I) := by
  let line := fun (t x : ℝ) => F ((x:ℂ)+(t:ℂ)*I)
  have inte {t} (ht : t∈uIcc a b) : Integrable (line t) := by
    have c : Continuous (line t) := continuous_iff_continuousAt.mpr (fun x =>
      (hF _ (by simpa using ht)).continuousAt.comp
        ((Complex.continuous_ofReal.add continuous_const).continuousAt (x:=x)))
    exact hm.mono' c.aestronglyMeasurable (ae_of_all _ (fun x => bound x t ht))
  let side := fun x : ℝ => ∫ t in a..b, line t x
  have est (x : ℝ) : ‖side x‖≤major x*|b-a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => bound x t (uIoc_subset_uIcc ht))
  have sideZero {l : Filter ℝ} (h : Tendsto major l (𝓝 0)) : Tendsto side l (𝓝 0) :=
    squeeze_zero_norm est (by simpa only [zero_mul] using h.mul_const |b-a|)
  have A := intervalIntegral_tendsto_integral (inte (left_mem_uIcc (a:=a) (b:=b)))
    (tendsto_neg_atTop_atBot (G:=ℝ)) (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
  have B := intervalIntegral_tendsto_integral (inte (right_mem_uIcc (a:=a) (b:=b)))
    (tendsto_neg_atTop_atBot (G:=ℝ)) (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
  have rect (r : ℝ) :
      (∫ x in -r..r, line a x)-(∫ x in -r..r, line b x)+I • side r-I • side (-r)=0 :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨-r,a⟩ ⟨r,b⟩
      (fun z hz => (hF z hz.2).differentiableWithinAt)
  have lim := (((A.sub B).add ((sideZero hi).const_smul I)).sub
    (((sideZero lo).comp tendsto_neg_atTop_atBot).const_smul I))
  have h := tendsto_nhds_unique lim (tendsto_const_nhds.congr (fun r => (rect r).symm))
  simpa only [smul_zero,add_zero,sub_zero,sub_eq_zero] using h

/-- The two endpoint estimates used in the contour calculus are
integrable and make both small and large circles vanish in operator norm. -/
def stripEnvelope (α C x : ℝ) :=
  if x≤0 then C*Real.exp (α*x) else C*Real.exp ((α-1)*x)

theorem stripEnvelope_properties {α : ℝ} (ha : α∈Ioo 0 1) (C : ℝ) :
    Integrable (stripEnvelope α C) ∧ Tendsto (stripEnvelope α C) atBot (𝓝 0) ∧
      Tendsto (stripEnvelope α C) atTop (𝓝 0) := by
  have a := (integrableOn_exp_mul_Iic ha.1 0).const_mul C
  have b := (integrableOn_exp_mul_Ioi (sub_neg.mpr ha.2) 0).const_mul C
  have h1 : IntegrableOn (stripEnvelope α C) (Iic 0) :=
    IntegrableOn.congr_fun a (fun x hx => by simp [stripEnvelope,show x≤0 from hx]) measurableSet_Iic
  have h2 : IntegrableOn (stripEnvelope α C) (Ioi 0) :=
    IntegrableOn.congr_fun b (fun x hx => by simp [stripEnvelope,not_le.mpr (show 0<x from hx)]) measurableSet_Ioi
  refine ⟨integrableOn_univ.mp (by simpa only [Iic_union_Ioi] using h1.union h2),?_,?_⟩
  · have h := (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos ha.1).2 (show Tendsto (fun x : ℝ => x) atBot atBot from tendsto_id))).const_mul C
    apply (show Tendsto (fun x => C*Real.exp (α*x)) atBot (𝓝 0) from by simpa using h).congr'
    filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
    simp [stripEnvelope,hx]
  · have h := (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (sub_neg.mpr ha.2)).2 (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id))).const_mul C
    apply (show Tendsto (fun x => C*Real.exp ((α-1)*x)) atTop (𝓝 0) from by simpa using h).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp [stripEnvelope,not_le.mpr hx]

end KdVFull.Endpoints
