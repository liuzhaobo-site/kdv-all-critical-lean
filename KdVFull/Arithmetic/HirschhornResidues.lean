module
public import KdVFull.Arithmetic.HirschhornPrimes

@[expose] public section
noncomputable section
namespace KdVFull.Arithmetic.Hirschhorn
open KdVFull.Arithmetic

theorem split_root {p : ℕ} (hp : p.Prime) (h : p%3=1) : ∃ s : ZMod p, root s ∧ s ≠ 1-s := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units]; omega
  obtain ⟨u,ou⟩ := exists_prime_orderOf_dvd_card 3 hd
  have ⟨e,ne⟩ := orderOf_eq_prime_iff.mp ou
  have e' : (u : ZMod p)^3=1 := congrArg Units.val e
  have n' : (u : ZMod p) ≠ 1 := fun he => ne (Units.ext he)
  have roots : ((u:ZMod p)-1)*((u:ZMod p)^2+u+1)=0 := by linear_combination e'
  have r := (mul_eq_zero.mp roots).resolve_left (sub_ne_zero.mpr n')
  have n3 : (3:ZMod p) ≠ 0 := by
    intro hh
    have he : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using hh)
    have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp he
    omega
  refine ⟨-u,by unfold root; linear_combination r,?_⟩
  intro he
  apply n3
  linear_combination 4*r + (2*(u:ZMod p)+1)*he

theorem inert_no_root {p : ℕ} (hp : p.Prime) (h : p%3=2) : ¬ ∃ s : ZMod p, root s := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  rintro ⟨s,hs⟩
  unfold root at hs
  have e : (-s)^3=1 := by linear_combination -(s+1)*hs
  have n : -s ≠ 1 := by
    intro hh
    have z : (3:ZMod p)=0 := by linear_combination hs+(s-2)*hh
    have he : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using z)
    have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp he
    omega
  have hn : -s ≠ 0 := by intro he; rw [he] at e; norm_num at e
  let u : (ZMod p)ˣ := Units.mk0 (-s) hn
  have hu : orderOf u=3 := orderOf_eq_prime (by apply Units.ext; exact e) (by
    intro he; exact n (congrArg Units.val he))
  have hd := orderOf_dvd_card (x := u)
  rw [hu,ZMod.card_units] at hd
  omega

theorem coords_iff_both {p : ℕ} (hp : p.Prime) {s : ZMod p} (ne : s ≠ 1-s) (z : Point) :
    eval s z=0 ∧ eval (1-s) z=0 ↔ (p:ℤ)∣z.1 ∧ (p:ℤ)∣z.2 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold eval
  constructor
  · rintro ⟨a,b⟩
    have e : (s-(1-s))*z.2=0 := by linear_combination a-b
    have y := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne)
    exact ⟨by simpa [y] using a,y⟩
  · rintro ⟨a,b⟩; simp [a,b]

theorem coords_inert {p : ℕ} (hp : p.Prime) (h : p%3=2) {z : Point} (hz : (p:ℤ)∣latticeNorm z) :
    (p:ℤ)∣z.1 ∧ (p:ℤ)∣z.2 := by
  let : Fact p.Prime := ⟨hp⟩
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hz
  simp only [latticeNorm,Int.cast_add,Int.cast_mul,Int.cast_pow] at eq
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_cases hy : (z.2:ZMod p)=0
  · simpa [hy] using eq
  exfalso
  apply inert_no_root hp h
  refine ⟨-(z.1:ZMod p)/z.2,?_⟩
  unfold root
  field_simp
  linear_combination eq

end KdVFull.Arithmetic.Hirschhorn
