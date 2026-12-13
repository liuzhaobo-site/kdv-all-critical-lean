module
public import KdVFull.Literature.LargeTimeCone
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
namespace KdVFull.Literature.LargeTime
open Finset Complex
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

/-- The control-amplitude variation at the constant nonzero reference
amplitude. It is real linear across the entire collection of planes. -/
def variation (f : ι → ℕ) (V : ι → ι → ℂ) (i : ι) (t : ℕ) : (ι → ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp
    ((conj (wave (phaseStep (samples f)) (f i) t)/((samples f:ℂ)*V i i)) •
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι => ℂ) i))

theorem reference_returns (f : ι → ℕ) (hf : ∀ i, 0<f i) (V : ι → ι → ℂ) (j : ι) :
    ∑ i, ∑ t ∈ range (samples f), wave (phaseStep (samples f)) (f j) t*V i j = 0 := by
  have hN : 0<samples f := by simp [samples]
  have hj := hf j
  have h₂ := samples_large f j j
  have hζ : IsPrimitiveRoot (phaseStep (samples f)) (samples f) :=
    Complex.isPrimitiveRoot_exp _ hN.ne'
  have nd : ¬ samples f ∣ f j := fun h => (show f j<samples f by omega).not_ge (Nat.le_of_dvd hj h)
  simp only [← Finset.sum_mul,wave_sum hζ,nd,ite_false,
    zero_mul,Finset.sum_const_zero]

/-- Fourier inversion of the derivative of the exact quadratic endpoint at
the all-ones reference. Each diagonal seed coefficient may have arbitrary
phase and arbitrary coupling to the other planes. -/
theorem linearized_rotation_right_inverse (f : ι → ℕ) (hf : ∀ i, 0<f i)
    (hinj : Function.Injective f) (V : ι → ι → ℂ) (hv : ∀ i, V i i ≠ 0)
    (z : ι → ℂ) (j : ι) :
    ∑ i, ∑ t ∈ range (samples f),
      ((2*(variation f V i t z:ℂ))*wave (phaseStep (samples f)) (f j) t)*V i j = z j := by
  classical
  let N := samples f
  have hN : 0<N := by simp [N,samples]
  have hζ : IsPrimitiveRoot (phaseStep N) N := Complex.isPrimitiveRoot_exp N hN.ne'
  have hj := hf j
  have h₂ : f j+f j<N := samples_large f j j
  have nd : ¬N ∣ f j := fun h => (show f j<N by omega).not_ge (Nat.le_of_dvd hj h)
  have piece (i : ι) : ∑ t ∈ range N,
      ((2*(variation f V i t z:ℂ))*wave (phaseStep N) (f j) t)*V i j =
      if i=j then z j else 0 := by
    let c := z i / ((N:ℂ)*V i i)
    have de (t : ℕ) : 2*(variation f V i t z:ℂ) =
        (weight (phaseStep N) c (f i) t:ℂ)-(2*(‖c‖:ℂ)) := by
      have va : variation f V i t z=(c*conj (wave (phaseStep N) (f i) t)).re := by
        change (conj (wave (phaseStep N) (f i) t)/((N:ℂ)*V i i)*z i).re=_
        congr 1
        unfold c
        ring
      rw [va]
      unfold weight
      push_cast
      ring
    simp only [de,←Finset.sum_mul,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,
      filter_coefficient hζ hN c (hf i) (hf j) (samples_large f i j),wave_sum hζ,nd,
      ite_false,mul_zero]
    by_cases eq : i=j
    · subst i
      simp [c]
      field_simp [hv j,show (N:ℂ) ≠ 0 by exact_mod_cast hN.ne']
    · simp [eq,hinj.ne eq]
  calc
    _ = ∑ i : ι, if i=j then z j else 0 := Finset.sum_congr rfl (fun i _ => piece i)
    _ = _ := by simp

end KdVFull.Literature.LargeTime
