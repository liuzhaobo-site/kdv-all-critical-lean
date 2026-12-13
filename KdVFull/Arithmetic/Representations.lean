module

public import KdV.Spectrum.Length
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace KdVFull.Arithmetic
open KdV.Spectrum

/-- Ordered, strictly positive lattice points in the first sector. -/
def reps (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (Q.sqrt + 1)) ×ˢ (Finset.range (Q.sqrt + 1))).filter
    (fun z => 0 < z.1 ∧ 0 < z.2 ∧ form z.1 z.2 = Q)

@[simp] theorem mem_reps {k l Q : ℕ} :
    (k,l) ∈ reps Q ↔ 0 < k ∧ 0 < l ∧ form k l = Q := by
  simp only [reps, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    obtain ⟨hk,hl,rfl⟩ := h
    refine ⟨⟨Nat.lt_succ_of_le (Nat.le_sqrt'.2 ?_), Nat.lt_succ_of_le (Nat.le_sqrt'.2 ?_)⟩, hk,hl,rfl⟩ <;>
      unfold form <;> omega

theorem swap_mem {k l Q : ℕ} (h : (k,l) ∈ reps Q) : (l,k) ∈ reps Q := by
  rcases mem_reps.mp h with ⟨hk,hl,rfl⟩
  exact mem_reps.mpr ⟨hl,hk,by unfold form; ring⟩

theorem diagonal_unique {k l Q : ℕ} (h : (k,k) ∈ reps Q) (g : (l,l) ∈ reps Q) : k = l := by
  have E := (mem_reps.mp h).2.2.trans (mem_reps.mp g).2.2.symm
  unfold form at E
  nlinarith only [E, sq_nonneg ((k : ℤ) - l)]

/-- The arithmetic cardinal is at least two exactly when a strict pair exists. -/
theorem two_le_card_iff_strict (Q : ℕ) :
    2 ≤ (reps Q).card ↔ ∃ k l : ℕ, (k,l) ∈ reps Q ∧ l < k := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,ha,⟨c,d⟩,hc,hne⟩ := Finset.one_lt_card.mp h
    by_cases h₁ : a = b
    · subst b
      rcases lt_trichotomy c d with h₂ | h₂ | h₂
      · exact ⟨d,c,swap_mem hc,h₂⟩
      · subst d
        exact (hne (by rw [diagonal_unique ha hc])).elim
      · exact ⟨c,d,hc,h₂⟩
    · rcases lt_or_gt_of_ne h₁ with H | H
      · exact ⟨b,a,swap_mem ha,H⟩
      · exact ⟨a,b,ha,H⟩
  · rintro ⟨k,l,h,hl⟩
    exact Finset.one_lt_card.mpr ⟨(k,l),h,(l,k),swap_mem h,fun e =>
      hl.ne' (congrArg Prod.fst e)⟩

theorem diagonal_length (n : ℕ) : length n n = 2 * Real.pi * n := by
  unfold length form
  push_cast
  rw [show ((n:ℝ)^2+n*n+n^2)/3=(n:ℝ)^2 by ring, Real.sqrt_sq (by positivity)]

theorem strict_or_integer {Q : ℕ} (hQ : (reps Q).Nonempty) :
    (∃ k l : ℕ, (k,l) ∈ reps Q ∧ l < k) ∨ ∃ n > 0, Q = 3 * n^2 := by
  obtain ⟨⟨k,l⟩,h⟩ := hQ
  rcases lt_trichotomy k l with e | e | e
  · exact Or.inl ⟨l,k,swap_mem h,e⟩
  · subst l
    obtain ⟨hk,_,rfl⟩ := mem_reps.mp h
    exact Or.inr ⟨k,hk,by unfold form; ring⟩
  · exact Or.inl ⟨k,l,h,e⟩

end KdVFull.Arithmetic
