module
public import KdVFull.Linear.PositiveResolvent
public import KdV.Control.YosidaLimit

@[expose] public section
noncomputable section
open Set NormedSpace KdV
open scoped RealInnerProductSpace
namespace KdVFull.Linear

/-- Positive-real resolvents; a choice at nonpositive parameters only makes
the family a total function for the bounded exponential formulas. -/
structure PositiveFamily (L : ℝ) where
  R : ℝ → IntervalL2 L →L[ℝ] IntervalL2 L
  graph : ∀ {r}, 0 < r → ∀ x f, OperatorGraph L x f ↔ x = R r (r • x+f)
  bound : ∀ {r}, 0 < r → ‖R r‖ ≤ r⁻¹

def positiveFamily {L : ℝ} (hL : 0 < L) : PositiveFamily L where
  R r := if h : 0 < r then (positive_resolvent hL h).choose else 0
  graph hr := by simpa only [dite_eq_left hr] using (positive_resolvent hL hr).choose_spec.1
  bound hr := by simpa only [dite_eq_left hr] using (positive_resolvent hL hr).choose_spec.2

namespace PositiveFamily
variable {L : ℝ} (P : PositiveFamily L)

def yosida (r : ℝ) : IntervalL2 L →L[ℝ] IntervalL2 L :=
  r • (ContinuousLinearMap.id ℝ _ - r • P.R r)

theorem pair {r : ℝ} (hr : 0 < r) (x : IntervalL2 L) :
    OperatorGraph L (x-r⁻¹ • P.yosida r x) (P.yosida r x) := by
  have e : x-r⁻¹ • P.yosida r x = r • P.R r x := by
    change x-r⁻¹ • (r • (x-r • P.R r x))=_
    rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]; abel
  rw [e]
  -- Apply the characterization directly to the scaled graph pair.
  apply (P.graph hr _ _).mpr
  change r • P.R r x = P.R r (r • (r • P.R r x) + r • (x-r • P.R r x))
  rw [← smul_add,add_sub_cancel,map_smul]

theorem yosida_accretive (hL : 0 < L) {r : ℝ} (hr : 0 < r) (x : IntervalL2 L) :
    0 ≤ ⟪P.yosida r x,x⟫ := by
  have h := graph_accretive hL (P.pair hr x)
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  linarith only [h,mul_nonneg (inv_nonneg.mpr hr.le) (sq_nonneg ‖P.yosida r x‖)]

theorem yosida_on_graph {x f : IntervalL2 L} (hg : OperatorGraph L x f) {r : ℝ} (hr : 0 < r) :
    P.yosida r x = r • P.R r f := by
  have e := (P.graph hr x f).mp hg
  rw [map_add,map_smul] at e
  change r • (x-r • P.R r x) = _
  rw [sub_eq_of_eq_add' e]

theorem yosida_bound {x f : IntervalL2 L} (hg : OperatorGraph L x f) {r : ℝ} (hr : 0 < r) :
    ‖P.yosida r x‖ ≤ ‖f‖ := by
  rw [P.yosida_on_graph hg hr,norm_smul,Real.norm_of_nonneg hr.le]
  calc
    _ ≤ r*(r⁻¹*‖f‖) := by gcongr; exact ((P.R r).le_opNorm f).trans (by gcongr; exact P.bound hr)
    _ = _ := by rw [← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

def yosidaEvolution (r t : ℝ) : IntervalL2 L →L[ℝ] IntervalL2 L := exp (t • (-P.yosida r))

theorem yosida_deriv (r t : ℝ) (x : IntervalL2 L) :
    HasDerivAt (fun s => P.yosidaEvolution r s x) (-(P.yosida r (P.yosidaEvolution r t x))) t := by
  simpa [yosidaEvolution] using
    (hasDerivAt_exp_smul_const' (-P.yosida r) t).clm_apply (hasDerivAt_const t x)

theorem yosida_contraction (hL : 0 < L) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (x : IntervalL2 L) :
    ‖P.yosidaEvolution r t x‖ ≤ ‖x‖ := by
  let y := fun s => P.yosidaEvolution r s x
  have hd (s : ℝ) := (P.yosida_deriv r s x).norm_sq
  have hmono : Antitone (fun s => ‖y s‖^2) := by
    apply antitone_of_deriv_nonpos (fun s => (hd s).differentiableAt)
    intro s
    rw [(hd s).deriv,inner_neg_right,real_inner_comm]
    linarith [P.yosida_accretive hL hr (y s)]
  have h := hmono ht
  change ‖P.yosidaEvolution r t x‖^2 ≤ ‖P.yosidaEvolution r 0 x‖^2 at h
  simpa [yosidaEvolution] using (le_of_sq_le_sq h (norm_nonneg _))

theorem yosida_velocity (hL : 0 < L) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    {x f : IntervalL2 L} (hg : OperatorGraph L x f) :
    ‖P.yosida r (P.yosidaEvolution r t x)‖ ≤ ‖f‖ := by
  have h : Commute (P.yosida r) (P.yosidaEvolution r t) := by
    apply Commute.exp_right
    apply ContinuousLinearMap.ext
    intro w
    change P.yosida r (t • (-(P.yosida r w))) = t • (-(P.yosida r (P.yosida r w)))
    rw [map_smul,map_neg]
  have he := DFunLike.congr_fun h.eq x
  change P.yosida r (P.yosidaEvolution r t x) = P.yosidaEvolution r t (P.yosida r x) at he
  rw [he]
  exact (P.yosida_contraction hL hr ht _).trans (P.yosida_bound hg hr)

end PositiveFamily
end KdVFull.Linear
