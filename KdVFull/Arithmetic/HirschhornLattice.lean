module
public import KdVFull.Arithmetic.DivisorFamilies
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
noncomputable section
namespace KdVFull.Arithmetic.Hirschhorn
open KdVFull.Arithmetic

abbrev Point := ℤ × ℤ

/-- Coordinates for omega²=omega−1. -/
def times (z w : Point) : Point := (z.1*w.1-z.2*w.2, z.1*w.2+z.2*w.1+z.2*w.2)
def conjugate (z : Point) : Point := (z.1+z.2,-z.2)
def scalar (a : ℤ) (z : Point) : Point := (a*z.1,a*z.2)

theorem norm_times (z w : Point) : latticeNorm (times z w) = latticeNorm z*latticeNorm w := by
  simp only [times,latticeNorm]
  ring

theorem norm_conjugate (z : Point) : latticeNorm (conjugate z) = latticeNorm z := by
  unfold latticeNorm conjugate
  ring

theorem norm_nonnegative (z : Point) : 0 ≤ latticeNorm z := by
  unfold latticeNorm
  nlinarith only [sq_nonneg (z.1+z.2),sq_nonneg z.1,sq_nonneg z.2]

theorem norm_zero (z : Point) : latticeNorm z = 0 ↔ z = (0,0) := by
  rcases z with ⟨x,y⟩
  change x^2+x*y+y^2=0 ↔ _
  constructor
  · intro h
    have hx : x=0 := by
      nlinarith only [h,sq_nonneg (x+2*y),sq_nonneg x]
    subst x
    simp_all
  · rintro h
    simp_all

theorem times_left_cancel {g : Point} (hg : 0 < latticeNorm g) {v w : Point}
    (h : times g v = times g w) : v=w := by
  have e := congrArg latticeNorm (show times g (v-w) = (0,0) by
    apply Prod.ext
    · change g.1*(v.1-w.1)-g.2*(v.2-w.2) = 0
      have := congrArg Prod.fst h
      change g.1*v.1-g.2*v.2 = g.1*w.1-g.2*w.2 at this
      linarith only [this]
    · change g.1*(v.2-w.2)+g.2*(v.1-w.1)+g.2*(v.2-w.2)=0
      have := congrArg Prod.snd h
      change g.1*v.2+g.2*v.1+g.2*v.2 = g.1*w.2+g.2*w.1+g.2*w.2 at this
      linarith only [this])
  rw [norm_times,show latticeNorm (0,0)=0 by decide,mul_eq_zero] at e
  exact sub_eq_zero.mp ((norm_zero _).mp (e.resolve_left hg.ne'))

theorem balanced_bound (a : ℤ) {n : ℕ} (hn : 0 < n) :
    -(n:ℤ) ≤ 2*a.bmod n ∧ 2*a.bmod n ≤ n := by
  have low := Int.le_bmod (x := a) hn
  have high := Int.bmod_lt (x := a) hn
  omega

/-- Rounding the two coordinates of z/g gives remainder norm at most 3/4 of N(g). -/
theorem division (z g : Point) (hg : 0 < latticeNorm g) :
    ∃ q : Point, latticeNorm (z-times g q) < latticeNorm g := by
  let n := (latticeNorm g).toNat
  have hn : 0 < n := by dsimp [n]; omega
  have hcast : (n:ℤ) = latticeNorm g := Int.toNat_of_nonneg hg.le
  let p := times z (conjugate g)
  let q : Point := (p.1.bdiv n,p.2.bdiv n)
  let a := p.1.bmod n
  let b := p.2.bmod n
  have eq₁ : a+(latticeNorm g)*q.1=p.1 := by rw [← hcast]; exact Int.bmod_add_bdiv ..
  have eq₂ : b+(latticeNorm g)*q.2=p.2 := by rw [← hcast]; exact Int.bmod_add_bdiv ..
  have bounds₁ := balanced_bound p.1 hn
  have bounds₂ := balanced_bound p.2 hn
  change -(n:ℤ) ≤ 2*a ∧ 2*a ≤ (n:ℤ) at bounds₁
  change -(n:ℤ) ≤ 2*b ∧ 2*b ≤ (n:ℤ) at bounds₂
  have aa := mul_nonneg (sub_nonneg.mpr bounds₁.2) (show 0 ≤ (n:ℤ)+2*a by linarith only [bounds₁.1])
  have bb := mul_nonneg (sub_nonneg.mpr bounds₂.2) (show 0 ≤ (n:ℤ)+2*b by linarith only [bounds₂.1])
  have rem : times (z-times g q) (conjugate g) = (a,b) := by
    apply Prod.ext
    · dsimp only [p,times,conjugate,latticeNorm] at eq₁
      dsimp only [times,conjugate,Prod.fst_sub,Prod.snd_sub]
      linear_combination -eq₁
    · dsimp only [p,times,conjugate,latticeNorm] at eq₂
      dsimp only [times,conjugate,Prod.fst_sub,Prod.snd_sub]
      linear_combination -eq₂
  have er := congrArg latticeNorm rem
  rw [norm_times,norm_conjugate] at er
  change latticeNorm (z-times g q)*latticeNorm g=a^2+a*b+b^2 at er
  have e : 4*(a^2+a*b+b^2) ≤ 3*(n:ℤ)^2 := by nlinarith only [aa,bb,sq_nonneg (a-b)]
  rw [hcast] at e
  refine ⟨q,?_⟩
  apply lt_of_mul_lt_mul_right (a := latticeNorm g)
  · nlinarith only [e,er,sq_pos_of_pos hg]
  · exact hg.le

end KdVFull.Arithmetic.Hirschhorn
