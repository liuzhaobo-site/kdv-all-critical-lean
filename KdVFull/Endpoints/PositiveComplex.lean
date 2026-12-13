module
public import KdVFull.Linear.Yosida
public import KdV.Operator.ComplexResolvent

@[expose] public section
noncomputable section
open Set KdV MeasureTheory
open scoped InnerProductSpace
namespace KdVFull.Endpoints

def complexPositiveResolvent {L : ℝ} (hL : 0 < L) (r : ℝ) :
    IntervalCL2 L →L[ℂ] IntervalCL2 L :=
  complexify ((Linear.positiveFamily hL).R r)

theorem complexPositive_graph {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (x f : IntervalCL2 L) :
    ComplexOperatorGraph L x f ↔ x = complexPositiveResolvent hL r (r • x+f) := by
  let P := Linear.positiveFamily hL
  have re : rePart L (complexPositiveResolvent hL r (r • x + f)) =
      P.R r (r • rePart L x + rePart L f) := by
    rw [complexPositiveResolvent,(complexify_parts ..).1,map_add,map_smul]
  have im : imPart L (complexPositiveResolvent hL r (r • x + f)) =
      P.R r (r • imPart L x + imPart L f) := by
    rw [complexPositiveResolvent,(complexify_parts ..).2,map_add,map_smul]
  constructor
  · intro h
    exact complex_ext (((P.graph hr _ _).mp h.1).trans re.symm)
      (((P.graph hr _ _).mp h.2).trans im.symm)
  · intro h
    exact ⟨(P.graph hr _ _).mpr ((congrArg (rePart L) h).trans re),
      (P.graph hr _ _).mpr ((congrArg (imPart L) h).trans im)⟩

theorem complexPositive_bound {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    ‖complexPositiveResolvent hL r‖ ≤ r⁻¹ := by
  let P := Linear.positiveFamily hL
  have parts (w : IntervalCL2 L) : ‖w‖^2 = ‖rePart L w‖^2 + ‖imPart L w‖^2 := by
    have h := realPart_inner w w
    rw [inner_self_eq_norm_sq_to_K,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    change (((‖w‖:ℂ)^2).re:ℝ) = _ at h
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using h
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr.le)
  intro x
  have h (v : IntervalL2 L) : ‖P.R r v‖ ≤ r⁻¹*‖v‖ :=
    ((P.R r).le_opNorm v).trans (mul_le_mul_of_nonneg_right (P.bound hr) (norm_nonneg _))
  have sq (v : IntervalL2 L) : ‖P.R r v‖^2 ≤ (r⁻¹*‖v‖)^2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) (h v) 2
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [parts,mul_pow,parts x]
  change ‖rePart L (complexify (P.R r) x)‖^2 + ‖imPart L (complexify (P.R r) x)‖^2 ≤ _
  rw [(complexify_parts ..).1,(complexify_parts ..).2]
  nlinarith only [sq (rePart L x),sq (imPart L x)]

theorem complexPositive_solves {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (b : IntervalCL2 L) :
    ComplexOperatorGraph L (complexPositiveResolvent hL r b)
      (b-r • complexPositiveResolvent hL r b) := by
  apply (complexPositive_graph hL hr _ _).mpr
  rw [add_sub_cancel]

theorem complexPositive_difference {L r s : ℝ} (hL : 0 < L) (hr : 0 < r) (hs : 0 < s)
    (b : IntervalCL2 L) :
    complexPositiveResolvent hL s b - complexPositiveResolvent hL r b =
      (r-s) • complexPositiveResolvent hL s (complexPositiveResolvent hL r b) := by
  let v := complexPositiveResolvent hL r b
  let R := (complexPositiveResolvent hL s).restrictScalars ℝ
  have h := (complexPositive_graph hL hs _ _).mp (complexPositive_solves hL hr b)
  change v = R (s • v + (b-r • v)) at h
  rw [show s • v+(b-r • v) = b-(r-s) • v by rw [sub_smul]; abel,map_sub,map_smul] at h
  change R b - v = (r-s) • R v
  calc
    _ = R b - (R b - (r-s) • R v) := congrArg (fun w => R b-w) h
    _ = _ := by abel

theorem complexPositive_continuous {L : ℝ} (hL : 0 < L) (b : IntervalCL2 L) :
    ContinuousOn (fun r => complexPositiveResolvent hL r b) (Ioi 0) := by
  intro r hr
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let K := 2/r * (‖complexPositiveResolvent hL r b‖+1)
  have hr' : 0 < r := hr
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨min (r/2) (ε/K),lt_min (by positivity) (div_pos hε hK),?_⟩
  intro s hs hd
  rw [Real.dist_eq] at hd
  have hs' : r/2 < s := by linarith [(abs_lt.mp (lt_min_iff.mp hd).1).1]
  have hrb : s⁻¹ ≤ 2/r := by
    rw [←one_div]
    exact (div_le_div_iff₀ (show 0 < s from hs) hr').mpr (by linarith)
  rw [dist_eq_norm,complexPositive_difference hL hr hs,norm_smul,Real.norm_eq_abs,abs_sub_comm]
  apply lt_of_le_of_lt _ ((lt_div_iff₀ hK).mp (lt_min_iff.mp hd).2)
  gcongr
  calc
    _ ≤ ‖complexPositiveResolvent hL s‖*‖complexPositiveResolvent hL r b‖ :=
      (complexPositiveResolvent hL s).le_opNorm _
    _ ≤ K := by dsimp [K]; gcongr; exact (complexPositive_bound hL hs).trans hrb; linarith
end KdVFull.Endpoints
