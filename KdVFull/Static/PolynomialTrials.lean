module

public import KdVFull.Static.PotentialForm
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section
open KdV MeasureTheory Set Polynomial
namespace KdVFull.Static

/-- Evaluate real polynomials in the actual interval L² space. -/
def polyLp (L : ℝ) : Polynomial ℝ →ₗ[ℝ] IntervalL2 L where
  toFun p := (continuousOn_interval_memLp (L := L) p.continuousOn).toLp
  map_add' p q := by
    apply Lp.ext
    filter_upwards [(continuousOn_interval_memLp (L := L) (p+q).continuousOn).coeFn_toLp,
      (continuousOn_interval_memLp (L := L) p.continuousOn).coeFn_toLp,
      (continuousOn_interval_memLp (L := L) q.continuousOn).coeFn_toLp,
      Lp.coeFn_add (continuousOn_interval_memLp (L := L) p.continuousOn).toLp
        (continuousOn_interval_memLp (L := L) q.continuousOn).toLp] with x hs hp hq ha
    rw [hs,ha,Pi.add_apply,hp,hq,eval_add]
  map_smul' c p := by
    apply Lp.ext
    filter_upwards [(continuousOn_interval_memLp (L := L) (c • p).continuousOn).coeFn_toLp,
      (continuousOn_interval_memLp (L := L) p.continuousOn).coeFn_toLp,
      Lp.coeFn_smul c (continuousOn_interval_memLp (L := L) p.continuousOn).toLp]
      with x hcp hp hc
    rw [RingHom.id_apply,hcp,hc,Pi.smul_apply,hp,eval_smul]

theorem polyLp_ae (L : ℝ) (p : Polynomial ℝ) :
    ⇑(polyLp L p) =ᵐ[intervalMeasure L] fun x => p.eval x :=
  (continuousOn_interval_memLp (L := L) p.continuousOn).coeFn_toLp

theorem polyLp_injective {L : ℝ} (hL : 0 < L) : Function.Injective (polyLp L) := by
  intro p q he
  have hae := polyLp_ae L p
  rw [he] at hae
  have same := interval_trace_unique hL (hae.symm.trans (polyLp_ae L q)) p.continuousOn q.continuousOn
  exact p.eq_of_infinite_eval_eq q ((Icc_infinite hL).mono fun x hx => same hx)

theorem traceConstant {L : ℝ} (hL : 0 < L) (c : ℝ) :
    rightTraceCLM hL.le (polyLp L (Polynomial.C c)) = L*c := by
  rw [rightTraceCLM,integralAt_eq]
  have hae := polyLp_ae L (Polynomial.C c)
  rw [intervalIntegral.integral_of_le hL.le,integral_Ioc_eq_integral_Ioo]
  change (∫ x, polyLp L (Polynomial.C c) x ∂intervalMeasure L) = L*c
  rw [integral_congr_ae hae]
  simp [intervalMeasure,Real.volume_Ioo,Measure.real,hL.le]

/-- The gradients x p(x) minus their spatial mean form an injective polynomial
family in the two-sided Dirichlet domain. -/
def polynomialGradients {L : ℝ} (hL : 0 < L) : Polynomial ℝ →ₗ[ℝ] FormDomain hL.le := by
  let xp : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ := LinearMap.mulLeft ℝ X
  let m : Polynomial ℝ →ₗ[ℝ] ℝ := (L⁻¹) •
    ((rightTraceCLM hL.le).toLinearMap.comp ((polyLp L).comp xp))
  let gradient := xp - m.smulRight (1 : Polynomial ℝ)
  apply ((polyLp L).comp gradient).codRestrict (rightTraceCLM hL.le).ker
  intro p
  change rightTraceCLM hL.le (polyLp L (xp p-(m p) • (1:Polynomial ℝ))) = 0
  rw [Algebra.smul_def,mul_one, map_sub, map_sub]
  change rightTraceCLM hL.le (polyLp L (xp p))-rightTraceCLM hL.le (polyLp L (Polynomial.C (m p))) = 0
  rw [traceConstant hL]
  change rightTraceCLM hL.le (polyLp L (xp p)) -
    L*(L⁻¹ * rightTraceCLM hL.le (polyLp L (xp p))) = 0
  rw [← mul_assoc,mul_inv_cancel₀ hL.ne',one_mul,sub_self]

theorem polynomialGradients_injective {L : ℝ} (hL : 0 < L) :
    Function.Injective (polynomialGradients hL) := by
  intro p q he
  let m := fun r : Polynomial ℝ => L⁻¹ * rightTraceCLM hL.le (polyLp L (X*r))
  have H : polyLp L (X*p - (m p) • (1:Polynomial ℝ)) =
      polyLp L (X*q - (m q) • (1:Polynomial ℝ)) := congrArg Subtype.val he
  have hp := polyLp_injective hL H
  simp only [Algebra.smul_def,mul_one] at hp
  change X*p-Polynomial.C (m p) = X*q-Polynomial.C (m q) at hp
  have h0 := congrArg (Polynomial.eval 0) hp
  simp only [eval_sub,eval_mul,eval_X,zero_mul,eval_C,zero_sub,neg_inj] at h0
  rw [h0] at hp
  exact mul_left_cancel₀ X_ne_zero (sub_left_inj.mp hp)

/-- Explicit j-dimensional trial subspace, for each j>0. -/
theorem existsRayleighTrial {L : ℝ} (hL : 0 < L) (j : ℕ) (hj : 0 < j) :
    Nonempty (RayleighTrial hL.le j) := by
  let basis := Polynomial.basisMonomials ℝ
  let b : Fin j → FormDomain hL.le := fun i => polynomialGradients hL (basis i.val)
  have hind : LinearIndependent ℝ b := by
    exact ((basis.linearIndependent.comp Fin.val Fin.val_injective).map'
      (polynomialGradients hL) (LinearMap.ker_eq_bot.mpr (polynomialGradients_injective hL)))
  let V := Submodule.span ℝ (range b)
  let i : Fin j := ⟨0,hj⟩
  have hv : b i ∈ V := Submodule.subset_span ⟨i,rfl⟩
  have hn : formState hL.le (b i) ≠ 0 := by
    intro hz
    have he : formState hL.le (b i) = formState hL.le 0 := by simpa using hz
    exact hind.ne_zero i (formState_injective hL he)
  refine ⟨⟨V,FiniteDimensional.span_of_finite ℝ (finite_range b),?_,?_⟩⟩
  · simpa [V] using finrank_span_eq_card hind
  · refine ⟨(‖formState hL.le (b i)‖)⁻¹ • b i,V.smul_mem _ hv,?_⟩
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

/-- For all positive indices, the actual interval Dirichlet min–max levels
are bounded-L²-potential Lipschitz, with no trial-space or spectral hypothesis. -/
theorem allVariationalLevelsLipschitz {L : ℝ} (hL : 0 < L) (j : ℕ) (hj : 0 < j)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ K ≥ 0, ∀ a b : IntervalL2 L, ‖a‖ ≤ R → ‖b‖ ≤ R →
      |variationalLevel hL.le j a - variationalLevel hL.le j b| ≤ K*‖a-b‖ :=
  (existsRayleighTrial hL j hj).elim (fun P => variationalLevelLipschitzOfTrial hL P hR)

end KdVFull.Static
