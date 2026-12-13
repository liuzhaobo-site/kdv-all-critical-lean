module
public import KdVFull.Linear.EllipticSlices

@[expose] public section
noncomputable section
open Set KdV
namespace KdVFull.Spectrum

/-- A globally smooth real time jet for the physical Airy problem with
a single Neumann control. Every time derivative obeys the spatial graph. -/
structure ReturnGraphJet (L T : ℝ) where
  z : ℕ → ℝ → IntervalL2 L
  g : ℕ → ℝ → ℝ
  dz : ∀ n t, HasDerivAt (z n) (z (n+1) t) t
  dg : ∀ n t, HasDerivAt (g n) (g (n+1) t) t
  graph : ∀ n t, OperatorGraph L (z n t-g n t • shapeState L)
    (-z (n+1) t-g n t • slopeState L)
  collar : ∃ ε>0, ∀ n t, t≤ε ∨ T-ε≤t → z n t=0 ∧ g n t=0
  nonzero : ∃ t∈Ioo 0 T, z 0 t≠0

end KdVFull.Spectrum
