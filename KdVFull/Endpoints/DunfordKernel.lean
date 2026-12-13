module
public import KdVFull.Endpoints.ComplexSectorial
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

@[expose] public section
noncomputable section
open Complex Set KdV
namespace KdVFull.Endpoints
variable {L : ℝ} (hL : 0<L)
local notation "R" => complexPositiveResolvent hL 1
local notation "S" => (1-R)

theorem scalar_mul_composition (c : ℂ) (U V : IntervalCL2 L →L[ℂ] IntervalCL2 L) :
    (c • U)*V = c • (U*V) := by ext1 x; rfl

/-- The conventional integrand ζ^s(1+ζ)^(−m−1)(ζ−A)⁻¹ dζ on a ray,
in the logarithmic coordinate ζ=exp w, for s=m+α. -/
def dunfordKernel (α : ℝ) (m : ℕ) (w : ℂ) : IntervalCL2 L →L[ℂ] IntervalCL2 L :=
  (Complex.exp ((α:ℂ)*w)*(Complex.exp w/(1+Complex.exp w))^(m+1)) •
    (-rightResolvent hL (-Complex.exp w))

theorem dunfordKernel_principal_symbol {w : ℂ} (left : -Real.pi < w.im)
    (right : w.im ≤ Real.pi) (α : ℝ) (m : ℕ) :
    dunfordKernel hL α m w =
      (((Complex.exp w)^((m:ℂ)+(α:ℂ)) / (1+Complex.exp w)^(m+1))*Complex.exp w) •
        (-rightResolvent hL (-Complex.exp w)) := by
  unfold dunfordKernel
  congr 1
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _) _,Complex.log_exp left right,
    mul_add,mul_comm w (m:ℂ),Complex.exp_add,Complex.exp_nat_mul,mul_comm w (α:ℂ),div_pow,pow_succ]
  ring

theorem dunfordKernel_resolvent {w : ℂ} (hw : 0<(-Complex.exp w).re) (b x : IntervalCL2 L) :
    ComplexSobolevKdVGraph L x ((Complex.exp w) • x-b) ↔ x=(-rightResolvent hL (-Complex.exp w)) b := by
  simpa only [neg_smul,sub_neg_eq_add,map_neg,neg_apply,sub_eq_add_neg,neg_neg,add_comm] using
    rightResolvent_graph hL hw (-b) x

theorem dunfordKernel_zero {w : ℂ} (hp : 0<(-Complex.exp w).re) (hn : Complex.exp w≠ -1) (α : ℝ) :
    dunfordKernel hL α 0 w =
      Complex.exp ((α:ℂ)*w) • ((-rightResolvent hL (-Complex.exp w))*S) +
      (Complex.exp ((α:ℂ)*w)/(1+Complex.exp w)) • R := by
  rw [dunfordKernel,pow_one,←smul_smul,spectral_regularizer_add hL hp hn,smul_add,smul_smul,div_eq_mul_inv]

theorem dunfordKernel_succ {w : ℂ} (hp : 0<(-Complex.exp w).re) (hn : Complex.exp w≠ -1)
    (α : ℝ) (m : ℕ) :
    dunfordKernel hL α (m+1) w = dunfordKernel hL α m w*S+
      (Complex.exp ((α:ℂ)*w)*(Complex.exp w/(1+Complex.exp w))^(m+1)/(1+Complex.exp w)) • R := by
  simp only [dunfordKernel]
  rw [pow_succ _ (m+1),←mul_assoc,←smul_smul,spectral_regularizer_add hL hp hn,smul_add,
    smul_smul,scalar_mul_composition]
  simp only [div_eq_mul_inv]

end KdVFull.Endpoints
