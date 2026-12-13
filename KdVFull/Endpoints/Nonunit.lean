module
public import KdV.Paper.NguyenEndpoints
public import KdV.Paper.PrincipalCorollary

@[expose] public section
noncomputable section
namespace KdVFull.Endpoints
open KdV KdV.Spectrum

/-- Actual Nguyen solutions and the fixed small control ball of the present
Theorem 1.2, for all represented Q with nonunit phase. -/
theorem nonunit_terminal {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hq : form k l % 3 ≠ 0) :
    let L := length k l
    ∃ T₀ η r c : ℝ, 0 < T₀ ∧ 0 < η ∧ 0 < r ∧ 0 < c ∧
      ∃ ψ : SmoothInput L, testState ψ ≠ 0 ∧ ∀ T, 0 < T → T ≤ T₀ →
      ∀ ρ, 0 < ρ → ρ < r → ∀ u : IntervalL2 T, ‖u‖ < η →
      (∃ y, NguyenSolution (ρ • testState ψ,u) y) ∧
      ∀ y, NguyenSolution (ρ • testState ψ,u) y → c*ρ ≤ ‖y T‖ :=
  paper_obstruction_nguyen _ ⟨k,l,hk,hl,(admissible_iff k l).mpr hq,rfl⟩

theorem nonunitCritical {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (hq : form k l % 3 ≠ 0) :
    Critical (length k l) := ⟨k,l,hk,hl,(admissible_iff k l).mpr hq,rfl⟩

/-- Corollary 1.4 on the real principal graph used by the imported project,
with the same time interval for every nonnegative exponent. -/
theorem nonunit_powers {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (hq : form k l % 3 ≠ 0) :
    let hc := nonunitCritical hk hl hq
    ∃ T₀ > 0, ∀ T, 0 < T → T ≤ T₀ →
      (∀ s : ℝ, ∀ hs : 0 ≤ s, ¬ StrongNull T s (kdVPrincipalInclusion hc s hs) ∧
        ¬ StrongExact T s (kdVPrincipalInclusion hc s hs)) ∧
      IsLeast {s : ℝ | ∃ hs : 0 ≤ s, ¬ StrongNull T s (kdVPrincipalInclusion hc s hs)} 0 :=
  paper_principal_corollary _ (nonunitCritical hk hl hq)

end KdVFull.Endpoints
