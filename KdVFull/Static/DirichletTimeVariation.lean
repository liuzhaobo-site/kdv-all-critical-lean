module
public import KdVFull.Static.DirichletProduct
public import KdVFull.Static.Variation

@[expose] public section
noncomputable section
open KdV Set MeasureTheory
open scoped RealInnerProductSpace
namespace KdVFull.Static

private theorem ac_of_local_domination {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {T δ C : ℝ}
    {f : ℝ → Y} {g : ℝ → X} (hT : 0≤T) (hδ : 0<δ) (hC : 0<C)
    (hg : AbsolutelyContinuousOnInterval g 0 T)
    (hd : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist s t < δ → dist (f s) (f t) ≤ C*dist (g s) (g t)) :
    AbsolutelyContinuousOnInterval f 0 T := by
  apply (absolutelyContinuousOnInterval_iff _ _ _).mpr
  intro ε hε
  obtain ⟨η,hη,H⟩ := (absolutelyContinuousOnInterval_iff _ _ _).mp hg (ε/C) (div_pos hε hC)
  refine ⟨min δ η,lt_min hδ hη,?_⟩
  intro E hE hs
  have hsum := H E hE (hs.trans_le (min_le_right _ _))
  have small (i) (hi : i ∈ Finset.range E.1) : dist (E.2 i).1 (E.2 i).2 < δ :=
    (Finset.single_le_sum (fun k _ => @dist_nonneg _ _ (E.2 k).1 (E.2 k).2) hi).trans_lt
      (hs.trans_le (min_le_left ..))
  calc
    _ ≤ ∑ i ∈ Finset.range E.1, C*dist (g (E.2 i).1) (g (E.2 i).2) := by
      apply Finset.sum_le_sum
      intro i hi
      have he := hE.1 i hi
      rw [uIcc_of_le hT] at he
      exact hd _ he.1 _ he.2 (small i hi)
    _ = C*(∑ i ∈ Finset.range E.1,dist (g (E.2 i).1) (g (E.2 i).2)) := Finset.mul_sum .. |>.symm
    _ < ε := by simpa [mul_comm C] using (lt_div_iff₀ hC).mp hsum

/-- Absolute continuity of the vector-valued Bochner primitive follows by
dominating all its increments by the scalar primitive of the norm. -/
theorem intervalPrimitiveAC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0≤T) {r : ℝ → E} (hi : IntervalIntegrable r volume 0 T) :
    AbsolutelyContinuousOnInterval (fun t => ∫ x in (0:ℝ)..t,r x) 0 T := by
  have sub (s : ℝ) (hs : s ∈ Icc 0 T) : IntervalIntegrable r volume 0 s :=
    hi.mono_set (uIcc_subset_Icc ⟨le_rfl,hT⟩ hs |>.trans (uIcc_of_le hT ▸ Subset.rfl))
  apply ac_of_local_domination hT zero_lt_one zero_lt_one
    (hi.norm.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc)
  intro s hs t ht _
  rw [one_mul,dist_eq_norm,Real.dist_eq,intervalIntegral.integral_interval_sub_left (sub s hs) (sub t ht),
    intervalIntegral.integral_interval_sub_left (sub s hs).norm (sub t ht).norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- Absolute continuity follows from the actual normalized overlap and mixed
products, as soon as the potential curve in the clamped dual is AC. -/
theorem spectralACOfTwoTimes {L T : ℝ} (hL : 0<L) (hT : 0≤T) (j : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ → IntervalL2 L} (ca : ContinuousOn a (Icc 0 T))
    {A : ℝ → StrongDual ℝ E} (hA : AbsolutelyContinuousOnInterval A 0 T)
    (product : IntervalL2 L × IntervalL2 L → E) (cp : Continuous product)
    (two : ∀ s t, (orderedValue hL (a s) j-orderedValue hL (a t) j)*
       ⟪orderedState hL (a s) j,orderedState hL (a t) j⟫ =
       -((A s-A t) (product (a s,a t)))) :
    AbsolutelyContinuousOnInterval (fun t => orderedValue hL (a t) j) 0 T := by
  let u := fun t => orderedState hL (a t) j
  have cu : ContinuousOn u (Icc 0 T) := (orderedJetContinuous hL j).fst.comp_continuousOn ca
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous cu) (1/2) (by norm_num)
  have cp' : ContinuousOn (fun st : ℝ × ℝ => product (a st.1,a st.2)) (Icc 0 T ×ˢ Icc 0 T) :=
    cp.comp_continuousOn (ca.prodMap ca)
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn cp'
  let C := 2*(|K|+1)
  apply ac_of_local_domination (C := C) hT hδ (by dsimp [C]; positivity) hA
  intro s hs t ht hst
  have hn : ‖u t‖ = 1 := (orderedState_spec hL (a t) j).2.1
  have ho : 1/2 ≤ |⟪u s,u t⟫| := by
    have hh := hclose s hs t ht hst
    have hin := abs_real_inner_le_norm (u s-u t) (u t)
    rw [inner_sub_left,real_inner_self_eq_norm_sq,hn] at hin
    rw [dist_eq_norm] at hh
    linarith [le_abs_self ⟪u s,u t⟫,neg_le_abs (⟪u s,u t⟫-1^2)]
  have bp : ‖product (a s,a t)‖ ≤ |K|+1 := by
    have h := hK (s,t) ⟨hs,ht⟩
    linarith [le_abs_self K]
  rw [Real.dist_eq,dist_eq_norm]
  exact twoTimeLipschitz (A s-A t) _ (two s t) ho bp

end KdVFull.Static
