module
public import KdVFull.Literature.LargeTimeFilter

@[expose] public section
noncomputable section
namespace KdVFull.Literature.LargeTime
open Finset Complex
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

def samples (f : ι → ℕ) := 2*(∑ i, f i)+1
def phaseStep (N : ℕ) := Complex.exp (2*Real.pi*I/N)
def amplitude (f : ι → ℕ) (V : ι → ι → ℂ) (z : ι → ℂ) (i : ι) (t : ℕ) : ℝ :=
  Real.sqrt (weight (phaseStep (samples f)) (z i / ((samples f:ℂ)*V i i)) (f i) t)

theorem samples_large (f : ι → ℕ) (i j : ι) : f i+f j < samples f := by
  have h (k : ι) := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hi := h i
  have hj := h j
  unfold samples
  omega

/-- An explicit continuous square-root-scaled control for a full finite collection
of rotating planes. Each seed may have arbitrary components outside its own plane. -/
theorem positive_rotation_cone (f : ι → ℕ) (hf : ∀ i, 0<f i) (hinj : Function.Injective f)
    (V : ι → ι → ℂ) (hv : ∀ i, V i i ≠ 0) (z : ι → ℂ) (j : ι) :
    ∑ i, ∑ t ∈ range (samples f),
      ((amplitude f V z i t:ℂ)^2 * wave (phaseStep (samples f)) (f j) t) * V i j = z j := by
  classical
  let N := samples f
  have hN : 0<N := by simp [N,samples]
  have hζ : IsPrimitiveRoot (phaseStep N) N := Complex.isPrimitiveRoot_exp N hN.ne'
  have e (i : ι) : ∑ t ∈ range N,
      ((amplitude f V z i t:ℂ)^2 * wave (phaseStep N) (f j) t) * V i j =
        if i=j then z j else 0 := by
    let c := z i / ((N:ℂ)*V i i)
    have sq (t : ℕ) : (amplitude f V z i t:ℂ)^2=(weight (phaseStep N) c (f i) t:ℂ) := by
      rw [← Complex.ofReal_pow]
      exact congrArg Complex.ofReal (Real.sq_sqrt (weight_bounds hζ hN c (f i) t).1)
    simp only [sq,← Finset.sum_mul,filter_coefficient hζ hN c (hf i) (hf j) (samples_large f i j)]
    by_cases eq : i=j
    · subst i
      simp [c]
      field_simp [hv j,show (N:ℂ) ≠ 0 by exact_mod_cast hN.ne']
    · simp [eq,hinj.ne eq]
  calc
    _ = ∑ i : ι, (if i=j then z j else 0) := Finset.sum_congr rfl (fun i _ => e i)
    _ = _ := by simp

theorem amplitude_bounds (f : ι → ℕ) (V : ι → ι → ℂ) (z : ι → ℂ) (i : ι) (t : ℕ) :
    0 ≤ amplitude f V z i t ∧ amplitude f V z i t ≤
      Real.sqrt (4*‖z i / ((samples f:ℂ)*V i i)‖) := by
  have hN : 0<samples f := by simp [samples]
  exact ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt (weight_bounds (Complex.isPrimitiveRoot_exp _ hN.ne') hN _ _ _).2⟩

theorem amplitude_continuous (f : ι → ℕ) (V : ι → ι → ℂ) (i : ι) (t : ℕ) :
    Continuous (fun z : ι → ℂ => amplitude f V z i t) := by
  unfold amplitude weight
  fun_prop

end KdVFull.Literature.LargeTime
