module
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KdVFull.Rotating
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Value, time derivative, and the first three spatial derivatives at one point. -/
structure AiryJet where
  v : ℝ
  t : ℝ
  x : ℝ
  xx : ℝ
  xxx : ℝ

namespace AiryJet
def K (u : AiryJet) : ℝ := u.t + u.x + u.xxx
def prod (u v : AiryJet) : AiryJet :=
  ⟨u.v*v.v, u.t*v.v + u.v*v.t, u.x*v.v + u.v*v.x,
   u.xx*v.v+2*u.x*v.x+u.v*v.xx,
   u.xxx*v.v+3*u.xx*v.x+3*u.x*v.xx+u.v*v.xxx⟩

def recip (u : AiryJet) : AiryJet :=
  ⟨1/u.v, -u.t/u.v^2, -u.x/u.v^2, 2*u.x^2/u.v^3-u.xx/u.v^2,
    -(6*u.x^3)/u.v^4+6*u.x*u.xx/u.v^3-u.xxx/u.v^2⟩

/-- The analytic interpretation uses ordinary derivatives of functions on the line. -/
structure Represents (j : AiryJet) (f dx dxx : ℝ → ℝ → ℝ) (s z : ℝ) : Prop where
  val : f s z = j.v
  dt : HasDerivAt (fun r => f r z) j.t s
  dx₁ : HasDerivAt (f s) j.x z
  dx₂ : HasDerivAt (dx s) j.xx z
  dx₃ : HasDerivAt (dxx s) j.xxx z
  xval : dx s z = j.x
  xxval : dxx s z = j.xx

theorem Represents.prod {u v : AiryJet} {f fx fxx g gx gxx : ℝ → ℝ → ℝ}
    {s z : ℝ} (hf : u.Represents f fx fxx s z) (hg : v.Represents g gx gxx s z) :
    (u.prod v).Represents (fun r y => f r y*g r y)
      (fun r y => fx r y*g r y+f r y*gx r y)
      (fun r y => fxx r y*g r y+2*fx r y*gx r y+f r y*gxx r y) s z := by
  refine ⟨by simp [AiryJet.prod,hf.val,hg.val], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert hf.dt.mul hg.dt using 1
    simp [AiryJet.prod,hf.val,hg.val]
  · convert hf.dx₁.mul hg.dx₁ using 1
    simp [AiryJet.prod,hf.val,hg.val]
  · convert (hf.dx₂.mul hg.dx₁).add (hf.dx₁.mul hg.dx₂) using 1
    simp [AiryJet.prod,hf.val,hf.xval,hg.val,hg.xval]; ring
  · convert ((hf.dx₃.mul hg.dx₁).add ((hf.dx₂.const_mul 2).mul hg.dx₂)).add
      (hf.dx₁.mul hg.dx₃) using 1
    simp [AiryJet.prod,hf.val,hf.xval,hf.xxval,hg.val,hg.xval,hg.xxval]; ring
  · simp [AiryJet.prod,hf.val,hf.xval,hg.val,hg.xval]
  · simp [AiryJet.prod,hf.val,hf.xval,hf.xxval,hg.val,hg.xval,hg.xxval]

theorem Represents.recip {u : AiryJet} {f fx fxx : ℝ → ℝ → ℝ}
    {s z : ℝ} (hf : u.Represents f fx fxx s z) (hu : u.v ≠ 0) :
    u.recip.Represents (fun r y => 1/f r y) (fun r y => -fx r y / (f r y)^2)
      (fun r y => 2*(fx r y)^2/(f r y)^3-fxx r y/(f r y)^2) s z := by
  have hn : f s z ≠ 0 := hf.val ▸ hu
  refine ⟨by simp [AiryJet.recip,hf.val], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert hf.dt.fun_inv hn using 1 <;> simp [AiryJet.recip,one_div,hf.val]
  · convert hf.dx₁.fun_inv hn using 1 <;> simp [AiryJet.recip,one_div,hf.val]
  · convert hf.dx₂.neg.div (hf.dx₁.pow 2) (pow_ne_zero 2 hn) using 1
    simp [AiryJet.recip,hf.val,hf.xval]; field_simp; ring
  · convert ((((hf.dx₂.pow 2).const_mul 2).div (hf.dx₁.pow 3) (pow_ne_zero 3 hn)).sub
      (hf.dx₃.div (hf.dx₁.pow 2) (pow_ne_zero 2 hn))) using 1
    simp [AiryJet.recip,hf.val,hf.xval,hf.xxval]; field_simp; ring
  · simp [AiryJet.recip,hf.val,hf.xval]
  · simp [AiryJet.recip,hf.val,hf.xval,hf.xxval]

def sq (u : AiryJet) := u.prod u
def q (u : AiryJet) := 6*(u.x/u.v)^2
def qx (u : AiryJet) := 12*u.x*u.xx/u.v^2-12*u.x^3/u.v^3

theorem flux_derivative {u : AiryJet} {f fx fxx : ℝ → ℝ → ℝ} {s z : ℝ}
    (hf : u.Represents f fx fxx s z) (hu : u.v ≠ 0) :
    HasDerivAt (fun y => 6*(fx s y/f s y)^2) u.qx z := by
  have hn : f s z ≠ 0 := hf.val ▸ hu
  convert (((hf.dx₂.div hf.dx₁ hn).pow 2).const_mul 6) using 1
  simp [qx,hf.val,hf.xval]; field_simp; ring

/-- Both squared densities solve K(v)=∂ₓ(qv) for K(f)=3 fₓ fₓₓ / f. -/
theorem square_fluxes (u : AiryJet) (hu : u.v ≠ 0) (h : u.K = 3*u.x*u.xx/u.v) :
    u.sq.K = u.qx*u.sq.v+u.q*u.sq.x ∧
    u.recip.sq.K = u.qx*u.recip.sq.v+u.q*u.recip.sq.x := by
  have ht : u.t = 3*u.x*u.xx/u.v-u.x-u.xxx := by unfold K at h; linarith
  constructor <;> simp [sq, prod, recip, K, q, qx, ht] <;> field_simp <;> ring

theorem airy_of_lax (u : AiryJet) (a ax : ℝ) (hu : u.v ≠ 0)
    (h₂ : u.xx = -a*u.v) (h₃ : u.xxx = -ax*u.v-a*u.x)
    (ht : u.t = ax*u.v-(1+2*a)*u.x) : u.K = 3*u.x*u.xx/u.v := by
  unfold K
  rw [h₂,h₃,ht]
  field_simp
  ring

def affineCombo (A B C : ℝ) (u v : AiryJet) : AiryJet :=
  ⟨A*u.v+B*v.v+C,A*u.t+B*v.t,A*u.x+B*v.x,A*u.xx+B*v.xx,A*u.xxx+B*v.xxx⟩

def hDensity (u : AiryJet) := affineCombo 0 1 (-1) u.sq u.recip.sq
def bDensity (u : AiryJet) := affineCombo (1/2) (1/2) (-1) u.sq u.recip.sq

/-- The two fluxes are deduced from the Lax pair itself. -/
theorem reciprocal_balances (u : AiryJet) (a ax : ℝ) (hu : u.v ≠ 0)
    (h₂ : u.xx = -a*u.v) (h₃ : u.xxx = -ax*u.v-a*u.x)
    (ht : u.t = ax*u.v-(1+2*a)*u.x) :
    u.hDensity.K = u.qx*(1+u.hDensity.v)+u.q*u.hDensity.x ∧
    u.bDensity.K = u.qx*(1+u.bDensity.v)+u.q*u.bDensity.x := by
  obtain ⟨hs,hr⟩ := square_fluxes u hu (airy_of_lax u a ax hu h₂ h₃ ht)
  unfold K at hs hr
  constructor <;> simp only [K,hDensity,bDensity,affineCombo]
  · linear_combination hr
  · linear_combination hs/2+hr/2

theorem density_values (u : AiryJet) (hu : u.v ≠ 0) :
    u.hDensity.v = 1/u.v^2-1 ∧ u.bDensity.v = (u.v-1/u.v)^2/2 ∧
      2*(1+u.hDensity.v)*u.bDensity.v = u.hDensity.v^2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [hDensity,bDensity,affineCombo,sq,prod,recip] <;>
    field_simp <;> ring

/-- The exact two flux traces at both Dirichlet endpoints, where fₓₓ vanishes. -/
theorem boundary_fluxes (u : AiryJet) (hu : u.v ≠ 0) (he : u.xx = 0) :
    u.q*u.recip.sq.v-u.recip.sq.xx = 0 ∧
    u.q*((u.sq.v+u.recip.sq.v)/2)-(u.sq.xx+u.recip.sq.xx)/2 = 2*u.x^2 := by
  constructor <;> simp [sq, prod, recip, q, he] <;> field_simp <;> ring

end AiryJet

/-- Exact cubic error in Step 2; the extra factor f−1 controls the relative error. -/
theorem endpoint_taylor {f : ℝ} (hf : 0 < f) :
    let h := 1/f^2-1
    let b := (f-1/f)^2/2
    h-b-((f-2)^2-1) = -((f-1)*(3*f+1)/(f+1)^2)*b := by
  dsimp
  have hp : f+1 ≠ 0 := by linarith
  field_simp [hf.ne',hp]
  ring

end
end KdVFull.Rotating
