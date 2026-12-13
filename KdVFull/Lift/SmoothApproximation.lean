module
public import KdV.Control.Closure
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

@[expose] public section
namespace KdVFull.Lift
open Set Filter KdV
open scoped Topology

abbrev SmoothControlBall (T η : ℝ) := {u : IntervalL2 T // ‖u‖ < η ∧ u ∈ smoothSubspace T}

/-- Graph closure of the classical solution assignment inside the fixed open
control ball, with the trajectory topology supplied by X. -/
def SmoothLimit {T η : ℝ} {X : Type*} [MetricSpace X] (S : SmoothControlBall T η → X)
    (u : IntervalL2 T) (y : X) : Prop :=
  ∃ v : ℕ → SmoothControlBall T η, Tendsto (fun n => (v n).1) atTop (𝓝 u) ∧
    Tendsto (fun n => S (v n)) atTop (𝓝 y)

theorem limit_pair_distance {T η : ℝ} {X : Type*} [MetricSpace X]
    {S : SmoothControlBall T η → X} {K : NNReal} (lip : LipschitzWith K S)
    {u v : IntervalL2 T} {y z : X} (hy : SmoothLimit S u y) (hz : SmoothLimit S v z) :
    dist y z ≤ K*dist u v := by
  obtain ⟨a,au,ay⟩ := hy
  obtain ⟨b,bv,bz⟩ := hz
  exact le_of_tendsto_of_tendsto' (ay.dist bz) (tendsto_const_nhds.mul (au.dist bv))
    (fun n => lip.dist_le_mul (a n) (b n))

/-- From a Lipschitz solution assignment on smooth controls alone, every
rough control in the same open L² ball has a unique trajectory in the
completed graph. This works for any complete metric trajectory space. -/
theorem unique_limit_for_rough_control {T η : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : SmoothControlBall T η → X} {K : NNReal} (lip : LipschitzWith K S)
    {u : IntervalL2 T} (hu : ‖u‖ < η) : ∃! y : X, SmoothLimit S u y := by
  obtain ⟨v,hv,hlim⟩ := approximate_inside_ball hu
  let a : ℕ → SmoothControlBall T η := fun n => ⟨v n,hv n⟩
  have ca : CauchySeq a := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := (Metric.cauchySeq_iff (u := v)).mp hlim.cauchySeq ε hε
    exact ⟨N,fun m hm n hn => hN m hm n hn⟩
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (lip.cauchySeq_comp ca)
  have lim : SmoothLimit S u y := ⟨a,hlim,hy⟩
  refine ⟨y,lim,fun z hz => dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)⟩
  simpa using limit_pair_distance lip hz lim

/-- A lower bound on a continuous terminal observable passes to every
trajectory in the closed graph. No Lipschitz estimate is needed for this step. -/
theorem terminal_bound_on_closure {T η : ℝ} {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
    {S : SmoothControlBall T η → X} {u : IntervalL2 T} {y : X} (hy : SmoothLimit S u y)
    {obs : X → E} (cobs : Continuous obs) {b : ℝ}
    (bound : ∀ v : SmoothControlBall T η, b ≤ ‖obs (S v)‖) : b ≤ ‖obs y‖ := by
  obtain ⟨v,_,hv⟩ := hy
  exact ge_of_tendsto' ((cobs.continuousAt.tendsto.comp hv).norm) (fun n => bound (v n))

end KdVFull.Lift
