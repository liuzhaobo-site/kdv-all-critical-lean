module
public import KdVFull.Linear.Wellposedness
public import KdV.Control.KernelResidual

@[expose] public section
noncomputable section
open Set MeasureTheory KdV KdVFull.Linear
open scoped ContDiff RealInnerProductSpace
namespace KdVFull.Rotating

def zeroTests (L T : ℝ) (y : ℝ → IntervalL2 L) :=
  ∀ (χ : SmoothInput L) (W : PositiveAdjoint χ) (a : SmoothInput T),
    (∫ t, deriv a t*⟪W.state,y t⟫+a t*(⟪W.state,y t⟫-⟪testState χ,y t⟫) ∂intervalMeasure T)=0

theorem zero_of_tests {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {y : ℝ → IntervalL2 L}
    (cy : ContinuousOn y (Icc 0 T)) (H : zeroTests L T y) (y₀ : y 0 = 0) : EqOn y 0 (Icc 0 T) := by
  let P := positiveFamily hL
  apply zero_of_regularized hL hT P cy
  intro t ht
  apply regularized_of_scalar P hL cy ht
  intro χ W
  let A := fun s => ⟪W.state,y s⟫
  let B := fun s => ⟪W.state,y s⟫-⟪testState χ,y s⟫
  have cA : ContinuousOn A (Icc 0 T) := continuousOn_const.inner cy
  have cB : ContinuousOn B (Icc 0 T) := cA.sub (continuousOn_const.inner cy)
  have dA : HasIntervalWeakDeriv T A B := by
    intro a
    have E := H χ W a
    change (∫ s, deriv a s*A s+a s*B s ∂intervalMeasure T)=0 at E
    rw [integral_add (f := fun s => deriv a s*A s) (g := fun s => a s*B s)
      ((smooth_memLp (testDerivative a)).integrable_mul (continuousOn_interval_memLp cA))
      ((smooth_memLp a).integrable_mul (continuousOn_interval_memLp cB))] at E
    linarith only [E]
  have z : A 0=0 := by simp [A,y₀]
  simpa only [z,sub_zero] using weakDeriv_trace_fundamental hT cA (continuousOn_interval_memLp cB) dA t ht

end KdVFull.Rotating
