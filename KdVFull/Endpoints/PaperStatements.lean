module
public import KdVFull.Static.EnergyDistribution
public import KdVFull.Spectrum.ReachableComplement
public import KdVFull.Endpoints.NonunitClassification
public import KdVFull.Arithmetic.Counting

@[expose] public section
noncomputable section
open Set KdV
namespace KdVFull.Paper

def IsCritical (L : ℝ) := ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ L = KdV.Spectrum.length k l
def IsStaticLength (L : ℝ) := ∃ n : ℕ, 0 < n ∧ L = 2*Real.pi*n

/-- A literal statement of Theorem 1.1. C is chosen before the direction,
and the energy assumption is used only for the quantitative conclusion. -/
def StaticObstruction : Prop :=
  ∀ n : ℕ, 0 < n → let L : ℝ := 2*Real.pi*n
    ∃ C > (0:ℝ), ∀ ψ : SmoothInput L, testState ψ ≠ 0 → (∀ x, 0 ≤ ψ x) →
      ∃ c > (0:ℝ), ∀ ρ > (0:ℝ), ∀ T > (0:ℝ), ∀ y : ℝ → IntervalL2 L,
      Static.DistributionKdV L T y →
      (y 0 = ρ • testState ψ → y T ≠ 0) ∧ (y 0 = 0 → y T ≠ ρ • testState ψ) ∧
      (∀ M : ℝ, IsGreatest ((fun t => ‖y t‖) '' Icc 0 T) M → M ≤ 1 →
        y 0 = ρ • testState ψ → c*ρ*Real.exp (-C*M*T) ≤ ‖y T‖)

def RotatingBoundAt (L : ℝ) : Prop :=
  ∃ T₀ η r c : ℝ, 0 < T₀ ∧ 0 < η ∧ 0 < r ∧ 0 < c ∧
    ∃ ψ : SmoothInput L, testState ψ ≠ 0 ∧ ∀ T, 0 < T → T ≤ T₀ →
    ∀ ρ, 0 < ρ → ρ < r → ∀ u : IntervalL2 T, ‖u‖ < η →
      (∃ y, NguyenSolution (ρ • testState ψ,u) y) ∧
      ∀ y, NguyenSolution (ρ • testState ψ,u) y → c*ρ ≤ ‖y T‖

/-- Test the dimension at every positive observation time. This formulation
also avoids using finrank zero as a proxy for an infinite dimension. -/
def RotatingObstruction : Prop :=
  ∀ L, ∀ hL : 0 < L, IsCritical L → ∀ S, ∀ hS : 0 < S,
    2 ≤ Module.rank ℝ (Spectrum.unreachable hL.le hS.le) → RotatingBoundAt L

def DimensionFormula : Prop :=
  ∀ k l : ℕ, ∀ hk : 0 < k, 0 < l → ∀ T, ∀ hT : 0 < T,
    let Q := KdV.Spectrum.form k l
    let M := Spectrum.unreachable (KdV.Spectrum.length_pos (l := l) hk).le hT.le
    FiniteDimensional ℝ M ∧ Module.finrank ℝ M = (Arithmetic.reps Q).card ∧
      (Module.finrank ℝ M : ℤ) = (∑ d ∈ Q.divisors, Arithmetic.chi3 d) - Arithmetic.squareTerm Q

def Classification : Prop :=
  ∀ L : ℝ, 0 < L →
    ((∀ T > (0:ℝ), LocallyNull (Endpoints.nguyenReach L T)) ↔ ¬ IsCritical L) ∧
    ((∀ T > (0:ℝ), Endpoints.exactSumBall (Endpoints.nguyenReach L T)) ↔ ¬ IsCritical L) ∧
    (IsStaticLength L → ∀ T > (0:ℝ),
      ¬ Endpoints.unrestrictedNull (Endpoints.nguyenReach L T) ∧
      ¬ Endpoints.unrestrictedFromZero (Endpoints.nguyenReach L T)) ∧
    (IsCritical L → ¬ IsStaticLength L → ∃ S U : ℝ, 0 < S ∧ 0 < U ∧
      (∀ T > (0:ℝ), T ≤ S → ¬ LocallyNull (Endpoints.nguyenReach L T)) ∧
      ∀ T, U < T → Endpoints.exactSumBall (Endpoints.nguyenReach L T))

theorem nonunit_rotating_bound {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hq : KdV.Spectrum.form k l % 3 ≠ 0) : RotatingBoundAt (KdV.Spectrum.length k l) :=
  Endpoints.nonunit_terminal hk hl hq

/-- Four fixed-time inputs suffice for all three parts of Corollary 1.3,
including the distinct small-time and large-time quantifiers. -/
theorem classification_of_control_results
    (noncritical : ∀ L > (0:ℝ), ¬ IsCritical L → ∀ T > (0:ℝ),
      Endpoints.exactSumBall (Endpoints.nguyenReach L T))
    (stat : ∀ L > (0:ℝ), IsStaticLength L → ∀ T > (0:ℝ),
      ¬ Endpoints.unrestrictedNull (Endpoints.nguyenReach L T) ∧
      ¬ Endpoints.unrestrictedFromZero (Endpoints.nguyenReach L T))
    (short : ∀ L > (0:ℝ), IsCritical L → ¬ IsStaticLength L → ∃ S > (0:ℝ),
      ∀ T > (0:ℝ), T ≤ S → ¬ LocallyNull (Endpoints.nguyenReach L T))
    (long : ∀ L > (0:ℝ), IsCritical L → ¬ IsStaticLength L → ∃ U > (0:ℝ),
      ∀ T, U < T → Endpoints.exactSumBall (Endpoints.nguyenReach L T)) : Classification := by
  intro L hL
  have fail (hc : IsCritical L) : ¬ ∀ T > (0:ℝ), LocallyNull (Endpoints.nguyenReach L T) := by
    intro all
    by_cases hs : IsStaticLength L
    · apply (stat L hL hs 1 zero_lt_one).1
      obtain ⟨r,hr,reachable⟩ := all 1 zero_lt_one 1 zero_lt_one
      exact ⟨r,hr,fun x hx => (reachable x hx).imp (fun u h => h.2)⟩
    · obtain ⟨S,hS,no⟩ := short L hL hc hs
      exact no S hS le_rfl (all S hS)
  have entails {T : ℝ} (he : Endpoints.exactSumBall (Endpoints.nguyenReach L T)) :=
    null_of_exact ((Endpoints.exactSumBall_iff _).mp he)
  refine ⟨⟨fun h hc => fail hc h,fun hn T ht => entails (noncritical L hL hn T ht)⟩,
    ⟨fun h hc => fail hc (fun T ht => entails (h T ht)),noncritical L hL⟩,stat L hL,?_⟩
  intro hc hs
  obtain ⟨S,hS,lo⟩ := short L hL hc hs
  obtain ⟨U,hU,hi⟩ := long L hL hc hs
  exact ⟨S,U,hS,hU,lo,hi⟩
end KdVFull.Paper
