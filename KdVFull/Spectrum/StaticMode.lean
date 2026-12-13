module
public import KdVFull.Spectrum.InvisibleModes

@[expose] public section
noncomputable section
open KdV Set MeasureTheory Real
open scoped ContDiff RealInnerProductSpace
namespace KdVFull.Spectrum

def staticValue (x : ℝ) := 1-cos x

theorem static_deriv : deriv staticValue = sin := by
  funext x
  exact ((hasDerivAt_cos x).const_sub 1).deriv.trans (neg_neg _)

theorem static_airy (x : ℝ) : deriv staticValue x + iteratedDeriv 3 staticValue x = 0 := by
  rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_one,static_deriv,
    Real.deriv_sin,Real.deriv_cos]
  simp

def staticWave (n : ℕ) : InvisibleWave (2*π*n) where
  val := fun _ => staticValue
  smooth := by change ContDiff ℝ ∞ (fun z : ℝ × ℝ => 1 - cos z.2); fun_prop
  pde := fun t x => by simpa using static_airy x
  ends := fun _ => by
    have hs : sin ((n:ℝ)*(2*π)) = 0 := by simpa using Real.sin_add_nat_mul_two_pi 0 n
    simp [staticValue,static_deriv,mul_comm (2*π) (n:ℝ),hs]

/-- The nonzero static mode is invisible to all right Neumann controls at
every finite time for lengths 2πn, including mixed lengths. -/
theorem static_line (n : ℕ) (hn : 0 < n) {T : ℝ} (hT : 0 < T) :
    let L := 2*π*n
    ∃ w : IntervalL2 L, ⇑w =ᵐ[intervalMeasure L] staticValue ∧ w ≠ 0 ∧
      w ∈ unreachable (L := L) (by dsimp [L]; positivity) hT.le := by
  have hL : 0 < 2*π*(n:ℝ) := by positivity
  let W := staticWave n
  let w := W.state hL.le T
  have hv : ⇑w =ᵐ[intervalMeasure (2*π*n)] staticValue := fieldState_ae hL.le _ W.smooth.continuous T
  refine ⟨w,hv,?_,W.mem_unreachable hL hT⟩
  intro hz
  rw [hz] at hv
  have hc : Continuous staticValue := by unfold staticValue; fun_prop
  have eq := interval_trace_unique hL (hv.symm.trans (Lp.coeFn_zero ℝ 2 _)) hc.continuousOn
    (continuousOn_const (c := (0:ℝ)))
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he := eq (show π ∈ Icc 0 (2*π*n) from ⟨pi_pos.le,by nlinarith [pi_pos]⟩)
  norm_num [staticValue] at he

end KdVFull.Spectrum
