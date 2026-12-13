module
public import KdVFull.Arithmetic.Sectors
public import KdVFull.Arithmetic.Representations
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.NumberTheory.Divisors

@[expose] public section
noncomputable section
namespace KdVFull.Arithmetic
open KdV.Spectrum

abbrev HalfSector (Q : ℕ) := {z // inSector z ∧ latticeNorm z = (Q:ℤ)}
abbrev Boundary (Q : ℕ) := {n : ℕ // 0 < n ∧ n^2 = Q}

theorem lift_norm (k l : ℕ) :
    latticeNorm ((k:ℤ),(l:ℤ)) = (form k l : ℕ) := by simp [latticeNorm,form]

def splitSector (Q : ℕ) : HalfSector Q ≃ (↥(reps Q) ⊕ Boundary Q) where
  toFun := fun ⟨⟨x,y⟩,⟨hx,hy⟩,hQ⟩ => by
    change 0 < x at hx
    change 0 ≤ y at hy
    have nx := Int.toNat_of_nonneg hx.le
    have ny := Int.toNat_of_nonneg hy
    have he : form x.toNat y.toNat = Q := by
      have castEq : (form x.toNat y.toNat : ℤ) = (Q:ℤ) := by
        rw [← lift_norm,nx,ny]
        exact hQ
      exact_mod_cast castEq
    by_cases h : y = 0
    · refine Sum.inr ⟨x.toNat,by omega,?_⟩
      subst y
      simpa [form] using he
    · exact Sum.inl ⟨(x.toNat,y.toNat),mem_reps.mpr ⟨by omega,by omega,he⟩⟩
  invFun
    | .inl ⟨(k,l),h⟩ => ⟨((k:ℤ),(l:ℤ)),⟨by change 0 < (k:ℤ); exact_mod_cast (mem_reps.mp h).1, by change 0 ≤ (l:ℤ); positivity⟩,
      (lift_norm k l).trans (by exact_mod_cast (mem_reps.mp h).2.2)⟩
    | .inr ⟨n,hn,hQ⟩ => ⟨((n:ℤ),0),⟨by change 0 < (n:ℤ); exact_mod_cast hn, le_rfl⟩,by simp [latticeNorm,← hQ]⟩
  left_inv := by
    rintro ⟨⟨x,y⟩,⟨hx,hy⟩,hQ⟩
    change 0 < x at hx
    change 0 ≤ y at hy
    by_cases h : y = 0
    · subst y
      simp [Int.toNat_of_nonneg hx.le]
    · simp [h,Int.toNat_of_nonneg hx.le, Int.toNat_of_nonneg hy]
  right_inv := by
    rintro (⟨⟨k,l⟩,h⟩ | ⟨n,hn,hQ⟩)
    · have hl : l ≠ 0 := (mem_reps.mp h).2.1.ne'
      simp [hl]
    · simp

instance boundarySubsingleton (Q : ℕ) : Subsingleton (Boundary Q) where
  allEq := by
    rintro ⟨m,_,hm⟩ ⟨n,_,hn⟩
    apply Subtype.ext
    change m = n
    nlinarith

def squareTerm (Q : ℕ) := if Q.sqrt^2 = Q then 1 else 0

theorem boundary_card {Q : ℕ} (hQ : 0 < Q) : Nat.card (Boundary Q) = squareTerm Q := by
  unfold squareTerm
  split_ifs with h
  · apply Nat.card_eq_one_iff_unique.mpr
    have pos : 0 < Q.sqrt := by
      by_contra! hz
      have he : Q.sqrt = 0 := by omega
      rw [he] at h
      omega
    exact ⟨inferInstance,⟨⟨Q.sqrt,pos,h⟩⟩⟩
  · have : IsEmpty (Boundary Q) := ⟨by
      rintro ⟨n,_,rfl⟩
      apply h
      rw [Nat.sqrt_eq']⟩
    simp

theorem integer_count {Q : ℕ} (hp : 0 < Q) :
    Nat.card {z // latticeNorm z = (Q:ℤ)} = 6 * ((reps Q).card + squareTerm Q) := by
  have E := (sectorEquiv (Q:ℤ) (by exact_mod_cast hp.ne')).symm.trans
    (Equiv.prodCongr (Equiv.refl (Fin 6)) (splitSector Q))
  rw [Nat.card_congr E, Nat.card_prod, Nat.card_sum, boundary_card hp]
  simp

def chi3 (n : ℕ) : ℤ := if n%3 = 0 then 0 else if n%3 = 1 then 1 else -1

/-- Proposition 2.1's divisor formula with Hirschhorn's exact integer
representation identity displayed as its sole arithmetic input. -/
theorem divisor_count_of_hirschhorn {Q : ℕ} (hp : 0 < Q)
    (hH : (Nat.card {z // latticeNorm z = (Q:ℤ)} : ℤ) = 6 * ∑ m ∈ Q.divisors, chi3 m) :
    ((reps Q).card : ℤ) = (∑ m ∈ Q.divisors, chi3 m) - squareTerm Q := by
  rw [integer_count hp] at hH
  push_cast at hH
  linarith

end KdVFull.Arithmetic
