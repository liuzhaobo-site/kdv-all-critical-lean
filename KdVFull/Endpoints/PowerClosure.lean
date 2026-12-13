module
public import KdVFull.Endpoints.PowerRegularizer

@[expose] public section
noncomputable section
open Set KdV MeasureTheory
namespace KdVFull.Endpoints
variable {L : ℝ} (hL : 0 < L)
local notation "R" => complexPositiveResolvent hL 1
local notation "S" => (1 - complexPositiveResolvent hL 1)

theorem shift_injective : Function.Injective R := by
  intro f g e
  have a := complexPositive_solves hL zero_lt_one f
  have b := complexPositive_solves hL zero_lt_one g
  rw [e] at a
  have hd := complex_ext (operatorGraph_singleValued hL a.1 b.1)
    (operatorGraph_singleValued hL a.2 b.2)
  exact sub_left_inj.mp hd

private theorem shift_pow_injective (m : ℕ) : Function.Injective (R^m) := by
  induction m with
  | zero => simpa using (Function.injective_id (α := IntervalCL2 L))
  | succ m ih =>
    intro x y e
    rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp] at e
    exact ih (shift_injective hL e)

theorem iterated_regularization {x f : IntervalCL2 L} {m : ℕ} (H : KdVComplexIterate L m x f) :
    (R^m) f = (S^m) x := by
  induction m generalizing x with
  | zero => simpa using H.symm
  | succ m ih =>
    obtain ⟨z,hz,H'⟩ := H
    have a : Commute R S := (Commute.one_right _).sub_right (Commute.refl _)
    calc
      _ = R ((R^m) f) := by rw [pow_succ',mul_apply_eq_comp]
      _ = R ((S^m) z) := congrArg _ (ih H')
      _ = (S^m) (R z) := DFunLike.congr_fun (a.pow_right m).eq z
      _ = (S^(m+1)) x := by rw [one_shift_on_graph hL hz,pow_succ,mul_apply_eq_comp]

private theorem iterate_snoc {x u f : IntervalCL2 L} {m : ℕ}
    (H : KdVComplexIterate L m x u) (g : ComplexOperatorGraph L u f) :
    KdVComplexIterate L (m+1) x f := by
  induction m generalizing x with
  | zero => exact ⟨f,H ▸ g,rfl⟩
  | succ m ih =>
    obtain ⟨v,p,q⟩ := H
    exact ⟨v,p,ih q⟩

theorem fractional_regularization {x u f : IntervalCL2 L} {m : ℕ} {α : ℝ} (ha : α ∈ Ioo 0 1)
    (H : KdVComplexIterate L m x u) (g : ComplexOperatorGraph L u f) :
    (R^(m+1)) (positiveFraction hL α f) = regularizedFraction hL α ((S^m) x) := by
  let A := (R^(m+1)).restrictScalars ℝ
  let v := (S^m) x
  have g' : A f = S v := by
    change (R^(m+1)) f = S ((S^m) x)
    rw [iterated_regularization hL (iterate_snoc H g),pow_succ',mul_apply_eq_comp]
  have i := positive_fraction_integrable hL ha g
  have j := regularized_kernel_integrable hL ha
  change A (_ • ∫ t in Ioi 0, axisIntegrand hL α f t) =
    (Real.sin (Real.pi*α)/Real.pi) • (∫ t in Ioi 0, regularizedKernel hL α t) v
  rw [map_smul,←A.integral_comp_comm i,ContinuousLinearMap.integral_apply j]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  rw [axisIntegrand,map_smul]
  change _ = t^(α-1) • complexPositiveResolvent hL t (S v)
  rw [←g']
  exact congrArg (fun w => t^(α-1) • w)
    (DFunLike.congr_fun ((positive_resolvents_commute hL ht zero_lt_one).pow_left (m+1)).eq f)

/-- Regularization by (1+A)⁻¹ is injective even when A has a kernel.
Consequently closing the positive Balakrishnan core defines an operator. -/
theorem positive_power_single_valued {s : ℝ} (hs : 0 ≤ s) {x y z : IntervalCL2 L}
    (hy : (x,y) ∈ closure (positivePowerCore hL s)) (hz : (x,z) ∈ closure (positivePowerCore hL s)) :
    y = z := by
  let m := ⌊s⌋₊
  by_cases eq : s = (⌊s⌋₊:ℝ)
  · have sub : closure (positivePowerCore hL s) ⊆
        {p : IntervalCL2 L × IntervalCL2 L | (R^m) p.2 = (S^m) p.1} := by
      apply closure_minimal _ (isClosed_eq ((R^m).continuous.comp continuous_snd) ((S^m).continuous.comp continuous_fst))
      intro p hp
      rw [positivePowerCore,ite_eq_left eq] at hp
      exact iterated_regularization hL hp
    exact shift_pow_injective hL m ((sub hy).trans (sub hz).symm)
  · let α := s-(m:ℝ)
    have ha : α ∈ Ioo 0 1 := ⟨sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le hs) (Ne.symm eq)),
      by dsimp [α,m]; linarith [Nat.lt_floor_add_one s]⟩
    let B := (regularizedFraction hL α).comp (S^m)
    have sub : closure (positivePowerCore hL s) ⊆
        {p : IntervalCL2 L × IntervalCL2 L | (R^(m+1)) p.2 = B p.1} := by
      apply closure_minimal _ (isClosed_eq ((R^(m+1)).continuous.comp continuous_snd) (B.continuous.comp continuous_fst))
      intro p hp
      rw [positivePowerCore,ite_eq_right eq] at hp
      obtain ⟨u,f,q,g,_,e⟩ := hp
      change (R^(m+1)) p.2 = B p.1
      rw [e]
      exact fractional_regularization hL ha q g
    exact shift_pow_injective hL (m+1) ((sub hy).trans (sub hz).symm)

end KdVFull.Endpoints
