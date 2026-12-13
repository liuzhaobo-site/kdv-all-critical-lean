module
public import KdVFull.Rotating.SliceArithmetic
public import KdVFull.Rotating.Primitive
public import KdV.Moment.PaperDerivative
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace KdVFull.Rotating

/-- Positive smooth continuation of the identity from [1/2,∞). It only
regularizes the auxiliary field away from the physical cylinder. -/
def positiveExtension (u : ℝ) := 1 + Real.smoothTransition (4*u-1)*(u-1)

theorem positiveExtension_pos (u : ℝ) : 0 < positiveExtension u := by
  by_cases hu : 4*u-1 ≤ 0
  · simp [positiveExtension,Real.smoothTransition.zero_of_nonpos hu]
  unfold positiveExtension
  have h₀ := Real.smoothTransition.nonneg (4*u-1)
  have h₁ := Real.smoothTransition.le_one (4*u-1)
  by_cases h : 1 ≤ u
  · nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 1-u by linarith)]

theorem positiveExtension_eq {u : ℝ} (h : 1/2 ≤ u) : positiveExtension u = u := by
  simp [positiveExtension,Real.smoothTransition.one_of_one_le (show 1 ≤ 4*u-1 by linarith)]

theorem positiveExtension_smooth : ContDiff ℝ 1 positiveExtension := by
  unfold positiveExtension
  fun_prop

theorem positiveExtension_deriv {u : ℝ} (hu : 1/2 < u) : deriv positiveExtension u = 1 := by
  have he : positiveExtension =ᶠ[𝓝 u] id :=
    (lt_mem_nhds hu).mono (fun _ hw => positiveExtension_eq hw.le)
  simpa using he.deriv_eq

namespace Slice
variable {L t : ℝ}

def lifted (F : KdV.Moment.ClassicalField L) (hp : ∀ z ∈ uIcc 0 L, 1/2 < F.val t z) : Slice L t where
  v s z := positiveExtension (F.val s z)
  dt s z := deriv positiveExtension (F.val s z)*F.dt s z
  x := F.dx t
  xx := F.dxx t
  xxx := F.dxxx t
  cont := positiveExtension_smooth.continuous.comp F.cont
  contDt := (positiveExtension_smooth.continuous_deriv_one.comp F.cont).mul F.contT
  time z hz s := ((positiveExtension_smooth.differentiable (by norm_num) _).hasDerivAt.comp s (F.time s z hz))
  space z hz := by
    have hf := F.space t z hz
    have he : (fun y => positiveExtension (F.val t y)) =ᶠ[𝓝 z] F.val t :=
      (hf.1.continuousAt.eventually (lt_mem_nhds (hp z hz))).mono
        (fun _ hy => positiveExtension_eq hy.le)
    exact ⟨hf.1.congr_of_eventuallyEq he,hf.2⟩
  contXXX := (F.contXXX t).continuousOn

def recip (u : Slice L t) (hne : ∀ s z, u.v s z ≠ 0) : Slice L t where
  v s z := 1/u.v s z
  dt s z := -u.dt s z/(u.v s z)^2
  x z := (u.asJet z).recip.x
  xx z := (u.asJet z).recip.xx
  xxx z := (u.asJet z).recip.xxx
  cont := continuous_const.div u.cont (fun p => hne p.1 p.2)
  contDt := by
    convert (u.contDt.neg.div (u.cont.pow 2) (fun p => pow_ne_zero 2 (hne p.1 p.2))) using 1
    rfl
  time z hz s := by
    convert (u.time z hz s).fun_inv (hne s z) using 1
    simp [one_div]
  space z hz := by
    have H := (u.represents hz).recip (hne t z)
    exact ⟨H.dx₁,H.dx₂,H.dx₃⟩
  contXXX := by
    have cv := (u.cv t).continuousOn (s := uIcc 0 L)
    have hn (n : ℕ) : ∀ z ∈ uIcc 0 L, (u.v t z)^n ≠ 0 := fun z _ => pow_ne_zero n (hne t z)
    exact ((((continuousOn_const.mul (u.cx.pow 3)).neg.div (cv.pow 4) (hn 4)).add
      (((continuousOn_const.mul u.cx).mul u.cxx).div (cv.pow 3) (hn 3))).sub
      (u.contXXX.div (cv.pow 2) (hn 2)))

def affine (A B C : ℝ) (u v : Slice L t) : Slice L t where
  v s z := A*u.v s z+B*v.v s z+C
  dt s z := A*u.dt s z+B*v.dt s z
  x z := A*u.x z+B*v.x z
  xx z := A*u.xx z+B*v.xx z
  xxx z := A*u.xxx z+B*v.xxx z
  cont := ((continuous_const.mul u.cont).add (continuous_const.mul v.cont)).add continuous_const
  contDt := (continuous_const.mul u.contDt).add (continuous_const.mul v.contDt)
  time z hz s := (((u.time z hz s).const_mul A).add ((v.time z hz s).const_mul B)).add_const C
  space z hz := by
    obtain ⟨u₁,u₂,u₃⟩ := u.space z hz
    obtain ⟨v₁,v₂,v₃⟩ := v.space z hz
    exact ⟨((u₁.const_mul A).add (v₁.const_mul B)).add_const C,
      (u₂.const_mul A).add (v₂.const_mul B),(u₃.const_mul A).add (v₃.const_mul B)⟩
  contXXX := (continuousOn_const.mul u.contXXX).add (continuousOn_const.mul v.contXXX)

def primitive (u : Slice L t) : Slice L t where
  v := rightPrimitive L u.v
  dt := rightPrimitive L u.dt
  x := u.v t
  xx := u.x
  xxx := u.xx
  cont := intervalIntegral.continuous_parametric_primitive_of_continuous u.cont
  contDt := intervalIntegral.continuous_parametric_primitive_of_continuous u.contDt
  time z hz s := KdV.Moment.integral_time_derivative L z s u.v u.dt u.cv u.contDt
    (fun y hy => u.time y (uIcc_subset_uIcc right_mem_uIcc hz hy))
  space z hz := ⟨primitive_space L t z (u.cv t),(u.space z hz).1,(u.space z hz).2.1⟩
  contXXX := u.cxx

def hField (u : Slice L t) (hn : ∀ s z, u.v s z ≠ 0) :=
  affine 0 1 (-1) (u.prod u) ((u.recip hn).prod (u.recip hn))

def bField (u : Slice L t) (hn : ∀ s z, u.v s z ≠ 0) :=
  affine (1/2) (1/2) (-1) (u.prod u) ((u.recip hn).prod (u.recip hn))

theorem hField_jet (u : Slice L t) (hn : ∀ s z, u.v s z ≠ 0) (z : ℝ) :
    ((u.hField hn).asJet z) = (u.asJet z).hDensity := rfl
theorem bField_jet (u : Slice L t) (hn : ∀ s z, u.v s z ≠ 0) (z : ℝ) :
    ((u.bField hn).asJet z) = (u.asJet z).bDensity := rfl

end Slice
end KdVFull.Rotating
