module
public import KdVFull.Endpoints.RealPowerGraph
public import KdVFull.Endpoints.ObstructionTheorems

@[expose] public section
noncomputable section
open Set KdV
namespace KdVFull.Paper

def powerReach {L : ℝ} (hL : 0 < L) (T : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (x : Endpoints.realPowerGraph hL hs) (u : IntervalL2 T) (z : Endpoints.realPowerGraph hL hs) : Prop :=
  Endpoints.nguyenReach L T (Endpoints.realPowerInclusion hL hs x) u (Endpoints.realPowerInclusion hL hs z)

/-- The control radius uses the real whole-line Sobolev restriction norm.
An extension is required even when the infimum over the empty set is 0. -/
def powerNull {L : ℝ} (hL : 0 < L) (T : ℝ) {s : ℝ} (hs : 0 ≤ s) : Prop :=
  ∀ η > (0:ℝ), ∃ δ > (0:ℝ), ∀ x, ‖x‖ < δ → ∃ u,
    (realExtensionNorms s u).Nonempty ∧ sInf (realExtensionNorms s u) < η ∧ powerReach hL T hs x u 0

def powerExact {L : ℝ} (hL : 0 < L) (T : ℝ) {s : ℝ} (hs : 0 ≤ s) : Prop :=
  ∀ η > (0:ℝ), ∃ δ > (0:ℝ), ∀ x z, ‖x‖+‖z‖ < δ → ∃ u,
    (realExtensionNorms s u).Nonempty ∧ sInf (realExtensionNorms s u) < η ∧ powerReach hL T hs x u z

def EndpointPowers : Prop :=
  ∀ L : ℝ, ∀ hL : 0 < L, IsCritical L →
    (∃ S > (0:ℝ), ∀ T > (0:ℝ), T ≤ S →
      (∀ s : ℝ, ∀ hs : 0 ≤ s, ¬ powerNull hL T hs ∧ ¬ powerExact hL T hs) ∧
      IsLeast {s : ℝ | ∃ hs : 0≤s, ¬ powerNull hL T hs} 0) ∧
    (IsStaticLength L → ∀ T > (0:ℝ), ∀ s : ℝ, ∀ hs : 0 ≤ s,
      ¬ Endpoints.unrestrictedNull (powerReach hL T hs) ∧ ¬ Endpoints.unrestrictedFromZero (powerReach hL T hs))

private theorem powers_short {L : ℝ} (hL : 0 < L) (h : RotatingBoundAt L) :
    ∃ S > (0:ℝ), ∀ T > (0:ℝ), T ≤ S → ∀ s : ℝ, ∀ hs : 0 ≤ s,
      ¬ powerNull hL T hs ∧ ¬ powerExact hL T hs := by
  obtain ⟨S,η,r,c,hS,hη,hr,hc,ψ,_,bound⟩ := h
  refine ⟨S,hS,?_⟩
  intro T hT hshort s hs
  obtain ⟨v,hv⟩ := Endpoints.compact_real_power hL hs ψ
  have fail : ¬ LocallyNull (powerReach hL T hs) := by
    apply not_locallyNull_of_ray hη hr hc v
    intro ρ hρ hρ' u hu z H
    obtain ⟨y,hy,hz⟩ := H
    change NguyenSolution (Endpoints.realPowerInclusion hL hs (ρ • v),u) y at hy
    rw [map_smul,hv] at hy
    have lb := (bound T hT hshort ρ hρ hρ' u hu).2 y hy
    rw [hz] at lb
    exact lb.trans (le_max_left ..)
  have no : ¬ powerNull hL T hs := by
    intro hn
    apply fail
    intro a ha
    obtain ⟨δ,hδ,reach⟩ := hn a ha
    refine ⟨δ,hδ,?_⟩
    intro x hx
    obtain ⟨u,ext,cost,hu⟩ := reach x hx
    exact ⟨u,(Endpoints.real_control_dominates hs u ext).trans_lt cost,hu⟩
  refine ⟨no,fun exactness => no ?_⟩
  intro a ha
  obtain ⟨d,hd,reach⟩ := exactness a ha
  exact ⟨d,hd,fun x hx => reach x 0 (by simpa using hx)⟩

private theorem static_power_failure {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (st : IsStaticLength L)
    {s : ℝ} (hs : 0 ≤ s) :
    ¬ Endpoints.unrestrictedNull (powerReach hL T hs) ∧ ¬ Endpoints.unrestrictedFromZero (powerReach hL T hs) := by
  obtain ⟨n,hn,rfl⟩ := st
  obtain ⟨_,_,b⟩ := static_obstruction n hn
  obtain ⟨ψ,nz,nn⟩ := positive_test_exists hL
  obtain ⟨_,_,ban⟩ := b ψ nz nn
  obtain ⟨v,hv⟩ := Endpoints.compact_real_power hL hs ψ
  apply Endpoints.unrestricted_failures (ψ := v)
  intro ρ hρ u
  constructor <;> rintro ⟨y,hy,hz⟩
  · simp only [map_smul,hv] at hy
    rw [map_zero] at hz
    have e := nguyen_to_energy hL hT hy
    exact (ban ρ hρ T hT y (Static.energySolution_distribution hL hT e)).1 e.2.1 hz
  · rw [map_zero] at hy
    rw [map_smul,hv] at hz
    have e := nguyen_to_energy hL hT hy
    exact (ban ρ hρ T hT y (Static.energySolution_distribution hL hT e)).2.1 e.2.1 hz

theorem endpoint_powers : EndpointPowers := by
  intro L hL hc
  obtain ⟨S,hS,short⟩ := powers_short hL (critical_ray hc)
  refine ⟨⟨S,hS,fun T hT hT' => ⟨short T hT hT',⟨le_rfl,(short T hT hT' 0 le_rfl).1⟩,
    fun _ hm => hm.choose⟩⟩,fun st _ hT _ hs => static_power_failure hL hT st hs⟩

end KdVFull.Paper
