module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace KdVFull.Static

/-- Replacing the state by σα+σ²β in the scaled quadratic KdV term, after
canceling the second-order forcing, produces the cubic and quartic fluxes. -/
theorem cubicForcing (σ α β αx βx : ℝ) :
    6*((σ*α+σ^2*β)/6)*((σ*αx+σ^2*βx)/6)-σ^2*α*αx/6 =
      σ^3*(αx*β+α*βx)/6 + σ^4*(2*β*βx)/12 := by ring

def wr {R : Type*} [CommRing R] (v vx w wx : R) : R := v * wx - vx * w

/-- First derivative of the Wronskian on the real spatial axis, allowing
complex profiles. -/
theorem wrDerivative {v v' w w' : ℝ → ℂ} {x : ℝ} {v'' w'' : ℂ}
    (hv : HasDerivAt v (v' x) x) (hw : HasDerivAt w (w' x) x)
    (hv' : HasDerivAt v' v'' x) (hw' : HasDerivAt w' w'' x) :
    HasDerivAt (fun y => wr (v y) (v' y) (w y) (w' y))
      (v x * w'' - v'' * w x) x := by
  have hleft : HasDerivAt (v*w') (v' x*w' x + v x*w'') x := hv.mul hw'
  have hright : HasDerivAt (v'*w) (v''*w x + v' x*w' x) x := hv'.mul hw
  exact (hleft.sub hright).congr_deriv (by ring)

/-- Algebraic fourth-order jet form of the Wronskian commutator for
`L = ∂ + ∂³`. -/
theorem wrKdV (v v1 v2 v3 v4 w w1 w2 w3 w4 : ℂ) :
    (v*w2-v2*w) + (2*v1*w3+v*w4-v4*w-2*v3*w1) =
    wr (v1+v3) (v2+v4) w w1 + wr v v1 (w1+w3) (w2+w4) +
      3 * (v1*(w1+w3)-(v1+v3)*w1) := by
  unfold wr
  ring

/-- The derivative of the Wronskian vanishes at a common Dirichlet endpoint;
the derivative values of the two profiles there are unrestricted. -/
theorem wrEndpoint {v v' w w' : ℝ → ℂ} {x : ℝ} {v'' w'' : ℂ}
    (hv : HasDerivAt v (v' x) x) (hw : HasDerivAt w (w' x) x)
    (hv' : HasDerivAt v' v'' x) (hw' : HasDerivAt w' w'' x)
    (h0 : v x = 0) (h1 : w x = 0) :
    wr (v x) (v' x) (w x) (w' x) = 0 ∧
      HasDerivAt (fun y => wr (v y) (v' y) (w y) (w' y)) 0 x := by
  exact ⟨by simp [wr, h0, h1], by simpa [h0, h1] using wrDerivative hv hw hv' hw'⟩

/-- The two product Wronskians in the comparison calculation form one total derivative. -/
theorem cubicWrCancellation (w w1 w2 y y1 y2 : ℂ) :
    -wr w w1 (y*y1) (y1*y1+y*y2) - wr (y*w1) (y1*w1+y*w2) y y1 =
      -(y1*wr w w1 y y1 + y*(w*y2-w2*y)) := by
  unfold wr
  ring

end KdVFull.Static
