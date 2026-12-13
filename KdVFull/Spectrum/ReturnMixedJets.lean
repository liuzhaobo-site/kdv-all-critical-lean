module
public import KdVFull.Spectrum.ReturnSpatialSlices

@[expose] public section
noncomputable section
open Set KdV
open scoped ContDiff
namespace KdVFull.Spectrum.ReturnSpatialSlices
variable {L T : ℝ} {J : ReturnGraphJet L T} (S : ReturnSpatialSlices J)

/-- ∂ₓᵐ∂ₜⁿu, recovered at all spatial orders by the physical Airy equation. -/
def mixed : ℕ → ℕ → ℝ → ℝ → ℝ
  | 0,n => S.u n
  | 1,n => S.p n
  | 2,n => S.q n
  | m+3,n => fun t x => -mixed m (n+1) t x-mixed (m+1) n t x

theorem mixed_regular (m n : ℕ) :
    Continuous (Function.uncurry (S.mixed m n)) ∧
    (∀ t x, HasDerivAt (fun s => S.mixed m n s x) (S.mixed m (n+1) t x) t) ∧
    ∀ t x, x∈Icc 0 L → HasDerivWithinAt (S.mixed m n t) (S.mixed (m+1) n t x) (Icc 0 L) x := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    match m with
    | 0 => exact ⟨S.cu n,S.du n,fun t x hx => (S.space n t x hx).1⟩
    | 1 => exact ⟨S.cp n,S.dp n,fun t x hx => (S.space n t x hx).2.1⟩
    | 2 => exact ⟨S.cq n,S.dq n,fun t x hx => (S.space n t x hx).2.2⟩
    | m+3 =>
      obtain ⟨a,b,c⟩ := ih m (by omega) (n+1)
      obtain ⟨g,h,k⟩ := ih (m+1) (by omega) n
      exact ⟨a.neg.sub g,fun t x => (b t x).neg.sub (h t x),
        fun t x hx => (c t x hx).neg.sub (k t x hx)⟩

theorem mixed_smooth_in_space (hL : 0<L) (m n : ℕ) (t : ℝ) :
    ContDiffOn ℝ ∞ (S.mixed m n t) (Icc 0 L) := by
  apply contDiffOn_infty.mpr
  intro k
  induction k generalizing m with
  | zero =>
    exact contDiffOn_zero.mpr (((S.mixed_regular m n).1.comp
      (f := fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id)).continuousOn)
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hL)]
    have d := (S.mixed_regular m n).2.2 t
    exact ⟨fun x hx => (d x hx).differentiableWithinAt,by simp,
      (ih (m+1)).congr (fun x hx => (d x hx).derivWithin (uniqueDiffOn_Icc hL x hx))⟩

theorem mixed_smooth_in_time (m n : ℕ) (x : ℝ) : ContDiff ℝ ∞ (fun t => S.mixed m n t x) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing n with
  | zero =>
    exact contDiff_zero.mpr ((S.mixed_regular m n).1.comp
      (f := fun t : ℝ => (t,x)) (continuous_id.prodMk continuous_const))
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    have d := fun t => (S.mixed_regular m n).2.1 t x
    exact ⟨fun t => (d t).differentiableAt,by simp,
      (show deriv (fun t => S.mixed m n t x) = (fun t => S.mixed m (n+1) t x) from
        funext fun t => (d t).deriv) ▸ ih (n+1)⟩

end KdVFull.Spectrum.ReturnSpatialSlices
