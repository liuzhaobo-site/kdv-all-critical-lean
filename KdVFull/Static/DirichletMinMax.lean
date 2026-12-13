module

public import KdVFull.Static.DirichletBasis
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
open KdV Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace KdVFull.Static

private theorem finitePair {ι : Type*} {L : ℝ} (hL : 0 < L) (a : IntervalL2 L)
    (i : ι → ℕ) (s : Finset ι) (c : ι → ℝ) (v : FormDomain hL.le) :
    shiftedBilinear hL.le a (∑ k ∈ s, c k • orderedGradient hL a (i k)) v =
    ∑ k ∈ s, c k * ((orderedValue hL a (i k) + dirichletShift a) *
      ⟪orderedState hL a (i k),formState hL.le v⟫) := by
  simp only [map_sum,map_smul,sum_apply,smul_apply,
    smul_eq_mul,(orderedGradient_spec hL a _).2]

private theorem finiteEnergy {ι : Type*} {L : ℝ} (hL : 0 < L) (a : IntervalL2 L)
    (i : ι → ℕ) (hi : Function.Injective i) (s : Finset ι) (c : ι → ℝ) :
    let w := ∑ k ∈ s, c k • orderedGradient hL a (i k)
    shiftedBilinear hL.le a w w = ∑ k ∈ s, (orderedValue hL a (i k)+dirichletShift a)*(c k)^2 ∧
      ‖formState hL.le w‖^2 = ∑ k ∈ s, (c k)^2 := by
  dsimp only
  have ho := (orderedState_orthonormal hL a).comp i hi
  have E : formState hL.le (∑ k ∈ s, c k • orderedGradient hL a (i k)) =
      ∑ k ∈ s, c k • orderedState hL a (i k) := by
    simp only [map_sum,map_smul,(orderedGradient_spec hL a _).1]
  constructor
  · rw [finitePair,E]
    apply Finset.sum_congr rfl
    intro k hk
    rw [show ⟪orderedState hL a (i k), ∑ k ∈ s, c k • orderedState hL a (i k)⟫ = c k
      from ho.inner_right_sum c hk]
    ring
  · rw [E,← real_inner_self_eq_norm_sq]
    simpa only [Function.comp_apply,RCLike.conj_to_real,pow_two] using ho.inner_sum c c s

/-- Weighted Bessel inequality for the actual shifted form. -/
theorem dirichletWeightedBessel {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (d : FormDomain hL.le)
    (s : Finset ℕ) : ∑ i ∈ s, (orderedValue hL a i+dirichletShift a)*
      ⟪formState hL.le d,orderedState hL a i⟫^2 ≤ shiftedBilinear hL.le a d d := by
  let c := fun i => ⟪formState hL.le d,orderedState hL a i⟫
  let w := ∑ i ∈ s, c i • orderedGradient hL a i
  let B := shiftedBilinear hL.le a
  have e1 : B w w = ∑ i ∈ s, (orderedValue hL a i+dirichletShift a)*(c i)^2 :=
    (finiteEnergy hL a id Function.injective_id s c).1
  have e2 : B w d = B w w := by
    rw [e1]
    change shiftedBilinear hL.le a (∑ i ∈ s, c i • orderedGradient hL a i) d = _
    have hh := finitePair hL a id s c d
    simp only [id_eq] at hh
    rw [hh]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [c]
    rw [real_inner_comm (formState hL.le d) (orderedState hL a i)]
    ring
  obtain ⟨k,hk,hh⟩ := shiftedBilinear_coercive hL.le a
  have h := (mul_nonneg (mul_nonneg hk.le (norm_nonneg (d-w))) (norm_nonneg _)).trans (hh (d-w))
  change 0 ≤ B (d-w) (d-w) at h
  simp only [map_sub,sub_apply] at h
  rw [show B d w = B w d from shiftedBilinear_symmetric hL.le a d w,e2] at h
  change _ ≤ B d d
  rw [← e1]
  linarith

/-- Rayleigh bound on the L²-orthogonal complement of the first j eigenstates. -/
theorem dirichletOrthogonalRayleigh {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (j : ℕ)
    (d : FormDomain hL.le) (horth : ∀ i < j, ⟪formState hL.le d,orderedState hL a i⟫ = 0) :
    orderedValue hL a j * ‖formState hL.le d‖^2 ≤ dirichletForm a d := by
  let u := formState hL.le d
  let t := orderedValue hL a j+dirichletShift a
  have hh (s : Finset ℕ) : t * (∑ i ∈ s, ⟪u,orderedState hL a i⟫^2) ≤ shiftedBilinear hL.le a d d := by
    rw [Finset.mul_sum]
    apply le_trans _ (dirichletWeightedBessel hL a d s)
    apply Finset.sum_le_sum
    intro i _
    rcases lt_or_ge i j with h|h
    · change _ * ⟪formState hL.le d,orderedState hL a i⟫^2 ≤ _
      simp only [horth i h,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,le_refl]
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact add_le_add_left ((orderedValue_strictMono hL a).monotone h) _
  have H := le_of_tendsto ((orderedState_parseval hL a u).const_mul t) (.of_forall hh)
  rw [shiftedBilinear_diagonal] at H
  dsimp only [t,u] at H
  linarith

private theorem upperCap {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (j : ℕ) :
    orderedValue hL a j ∈ rayleighCaps hL.le (j+1) a := by
  let b := fun i : Fin (j+1) => orderedGradient hL a i.val
  let V := Submodule.span ℝ (range b)
  have hi : LinearIndependent ℝ b := by
    apply LinearIndependent.of_comp (formState hL.le).toLinearMap
    convert ((orderedState_orthonormal hL a).comp Fin.val Fin.val_injective).linearIndependent using 1
    funext i
    exact (orderedGradient_spec hL a i.val).1
  let i₀ : Fin (j+1) := ⟨0,Nat.zero_lt_succ _⟩
  let P : RayleighTrial hL.le (j+1) := {
    space := V
    finite := FiniteDimensional.span_of_finite ℝ (finite_range b)
    dimension := by simpa [V] using finrank_span_eq_card hi
    normalized := ⟨b i₀,Submodule.subset_span ⟨i₀,rfl⟩,by
      change ‖formState hL.le (orderedGradient hL a i₀.val)‖ = 1
      rw [(orderedGradient_spec hL a i₀.val).1,(orderedState_spec hL a i₀.val).2.1]⟩ }
  refine ⟨P,?_⟩
  intro d hd h1
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (show d ∈ V from hd)
  change ∑ i, c i • orderedGradient hL a i.val = d at hc
  have H := finiteEnergy hL a Fin.val Fin.val_injective Finset.univ c
  dsimp only at H
  rw [hc,h1,shiftedBilinear_diagonal,h1] at H
  have le : (∑ i : Fin (j+1), (orderedValue hL a i.val+dirichletShift a)*(c i)^2) ≤
      (orderedValue hL a j+dirichletShift a)*(∑ i, (c i)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (add_le_add_left ((orderedValue_strictMono hL a).monotone (Nat.le_of_lt_succ i.isLt)) _) (sq_nonneg _)
  rw [← H.1,← H.2] at le
  linarith

set_option backward.isDefEq.respectTransparency false in
private theorem lowerCap {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (j : ℕ) {M : ℝ}
    (hM : M ∈ rayleighCaps hL.le (j+1) a) : orderedValue hL a j ≤ M := by
  obtain ⟨P,hP⟩ := hM
  have : FiniteDimensional ℝ P.space := P.finite
  let f : P.space →ₗ[ℝ] (Fin j → ℝ) := LinearMap.pi fun i =>
    ((innerSL ℝ (orderedState hL a i.val)).toLinearMap.comp (formState hL.le).toLinearMap).comp
      P.space.subtype
  have hrank : Module.finrank ℝ (Fin j → ℝ) < Module.finrank ℝ P.space := by
    rw [Module.finrank_pi, Fintype.card_fin, P.dimension]
    exact Nat.lt_succ_self j
  have hk : f.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (K := ℝ) (V := P.space)
    (V₂ := Fin j → ℝ) (f := f) hrank
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hn : formState hL.le v.val ≠ 0 := by
    intro h
    have hh := formState_injective hL (h.trans (map_zero _).symm)
    exact hv0 (Subtype.ext hh)
  let c := ‖formState hL.le v.val‖⁻¹
  let w := c • v.val
  have hw : w ∈ P.space := P.space.smul_mem _ v.property
  have hw1 : ‖formState hL.le w‖ = 1 := by
    change ‖formState hL.le (c • v.val)‖ = _
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hn))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)
  have hg := dirichletOrthogonalRayleigh hL a j w (by
    intro i hi
    have h0 := congrFun (LinearMap.mem_ker.mp hv) (⟨i,hi⟩ : Fin j)
    change ⟪orderedState hL a i,formState hL.le v.val⟫ = 0 at h0
    change ⟪formState hL.le (c • v.val),orderedState hL a i⟫ = 0
    rw [map_smul,real_inner_smul_left,real_inner_comm,h0,mul_zero])
  rw [hw1,one_pow,mul_one] at hg
  exact hg.trans (hP w hw hw1)

/-- Courant–Fischer counts from one in the trial dimension; the ordered
differential eigensystem is indexed by ℕ starting at zero. -/
theorem orderedValue_eq_minMax {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (j : ℕ) :
    orderedValue hL a j = variationalLevel hL.le (j+1) a := by
  have hu := upperCap hL a j
  exact le_antisymm (le_csInf ⟨_,hu⟩ (fun _ hm => lowerCap hL a j hm))
    (csInf_le (capsBoundedBelow hL.le _ a) hu)

theorem orderedValueLipschitz {L : ℝ} (hL : 0 < L) (j : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K ≥ 0, ∀ a b : IntervalL2 L, ‖a‖ ≤ R → ‖b‖ ≤ R →
      |orderedValue hL a j-orderedValue hL b j| ≤ K*‖a-b‖ := by
  simpa only [orderedValue_eq_minMax] using allVariationalLevelsLipschitz hL (j+1) (Nat.zero_lt_succ j) hR

theorem orderedValueContinuous {L : ℝ} (hL : 0 < L) (j : ℕ) :
    Continuous (fun a : IntervalL2 L => orderedValue hL a j) := by
  rw [continuous_iff_continuousAt]
  intro a
  let R := ‖a‖+1
  obtain ⟨K,hK,H⟩ := orderedValueLipschitz hL j (R := R) (by dsimp [R]; positivity)
  have hLip : LipschitzOnWith ⟨K,hK⟩ (fun b : IntervalL2 L => orderedValue hL b j)
      (Metric.ball 0 R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,dist_eq_norm]
    exact H x y (mem_ball_zero_iff.mp hx).le (mem_ball_zero_iff.mp hy).le
  have ha : a ∈ Metric.ball 0 R := mem_ball_zero_iff.mpr (by dsimp [R]; linarith)
  exact (hLip.continuousOn a ha).continuousAt (Metric.isOpen_ball.mem_nhds ha)

end KdVFull.Static
