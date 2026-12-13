module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KdVFull.Static

/-- The explicit free Dirichlet formula gives the threshold for every positive n. -/
theorem freeDirichletThreshold (n : ℕ) (hn : 0 < n) :
    ((n:ℝ)*Real.pi/(2*Real.pi*n))^2 = 1/4 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [Real.pi_ne_zero, hn']
  ring

/-- The min--max test space for the perturbed eigenvalue may be chosen once for
all positive amplitudes. `trial` is its normalized trial sphere, `mass` is
the weighted square, and `energy` is its free Rayleigh quotient. -/
theorem compactTrialGap {X : Type*} [TopologicalSpace X] {trial : Set X}
    (hk : IsCompact trial) (hne : trial.Nonempty) {mass energy : X → ℝ}
    {eigen : ℝ → ℝ} (hc : ContinuousOn mass trial)
    (hpos : ∀ x ∈ trial, 0 < mass x) (hfree : ∀ x ∈ trial, energy x ≤ 1/4)
    (hminmax : ∀ ρ > 0, ∀ b : ℝ,
      (∀ x ∈ trial, energy x - ρ/6 * mass x ≤ b) → eigen ρ ≤ b) :
    ∃ c > 0, ∀ ρ > 0, eigen ρ ≤ 1/4 - c*ρ := by
  obtain ⟨x, hx, hmin⟩ := hk.exists_isMinOn hne hc
  refine ⟨mass x / 6, by linarith [hpos x hx], ?_⟩
  intro ρ hρ
  apply hminmax ρ hρ
  intro y hy
  have hxy : mass x ≤ mass y := hmin hy
  nlinarith [hfree y hy, mul_le_mul_of_nonneg_left hxy hρ.le]

end KdVFull.Static
