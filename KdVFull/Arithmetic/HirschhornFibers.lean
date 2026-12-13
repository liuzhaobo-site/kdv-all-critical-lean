module
public import KdVFull.Arithmetic.HirschhornResidues
public import Mathlib.Data.Set.Card

@[expose] public section
noncomputable section
namespace KdVFull.Arithmetic.Hirschhorn
open KdVFull.Arithmetic Set

def fiber (n : ℕ) : Set Point := {z | latticeNorm z = (n:ℤ)}
def count (n : ℕ) : ℤ := (fiber n).ncard
def kernelPart {p : ℕ} (s : ZMod p) (N : ℕ) : Set Point := {z | z ∈ fiber N ∧ eval s z = 0}
def rationalPart (p N : ℕ) : Set Point :=
  {z | z ∈ fiber N ∧ (p:ℤ) ∣ z.1 ∧ (p:ℤ) ∣ z.2}

theorem fiber_finite (n : ℕ) : (fiber n).Finite := by
  rcases n.eq_zero_or_pos with rfl|hn
  · have h : fiber 0 = {(0,0)} := by ext z; exact norm_zero z
    rw [h]; exact finite_singleton _
  let : Finite (HalfSector n) := Finite.of_equiv _ (splitSector n).symm
  let : Finite ↥(fiber n) := Finite.of_equiv _ (sectorEquiv (n:ℤ) (by exact_mod_cast hn.ne'))
  exact Set.toFinite _

theorem kernel_count {p : ℕ} (hp : p.Prime) {s : ZMod p} (hs : root s) (n : ℕ) :
    ((kernelPart s (p*n)).ncard:ℤ) = count n := by
  obtain ⟨g,hg,gen⟩ := kernel_generator hp hs
  have hpos : (0:ℤ)<p := by exact_mod_cast hp.pos
  have h : kernelPart s (p*n) = times g '' fiber n := by
    ext z
    constructor
    · rintro ⟨hz,hk⟩
      obtain ⟨w,rfl⟩ := (gen z).mp hk
      change latticeNorm (times g w) = ((p*n:ℕ):ℤ) at hz
      rw [norm_times,hg,Nat.cast_mul] at hz
      exact ⟨w,mul_left_cancel₀ hpos.ne' hz,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      refine ⟨?_,(gen _).mpr ⟨w,rfl⟩⟩
      change latticeNorm (times g w) = ((p*n:ℕ):ℤ)
      rw [norm_times,hg,show latticeNorm w = (n:ℤ) from hw,Nat.cast_mul]
  rw [h,ncard_image_of_injective _ (fun _ _ he => times_left_cancel (hg.symm ▸ hpos) he)]
  rfl

theorem norm_scalar (p : ℤ) (z : Point) : latticeNorm (scalar p z)=p*(p*latticeNorm z) := by
  unfold scalar latticeNorm
  ring

theorem scalar_inj {p : ℕ} (hp : 0<p) : Function.Injective (scalar (p:ℤ)) := by
  intro a b he
  have h : (p:ℤ)≠0 := by exact_mod_cast hp.ne'
  exact Prod.ext (mul_left_cancel₀ h (congrArg Prod.fst he))
    (mul_left_cancel₀ h (congrArg Prod.snd he))

theorem coords_iff_scalar (p : ℕ) (z : Point) :
    (p:ℤ) ∣ z.1 ∧ (p:ℤ) ∣ z.2 ↔ ∃ w, z = scalar p w := by
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨(a,b),Prod.ext ha hb⟩
  · rintro ⟨w,rfl⟩
    exact ⟨⟨w.1,rfl⟩,⟨w.2,rfl⟩⟩

theorem rational_count_square {p : ℕ} (hp : 0<p) (n : ℕ) :
    ((rationalPart p (p*(p*n))).ncard:ℤ) = count n := by
  have ip : (p:ℤ)≠0 := by exact_mod_cast hp.ne'
  have h : rationalPart p (p*(p*n)) = scalar p '' fiber n := by
    ext z
    constructor
    · rintro ⟨hz,hk⟩
      obtain ⟨w,rfl⟩ := (coords_iff_scalar p z).mp hk
      change latticeNorm (scalar p w) = ((p*(p*n):ℕ):ℤ) at hz
      simp only [norm_scalar,Nat.cast_mul] at hz
      exact ⟨w,mul_left_cancel₀ ip (mul_left_cancel₀ ip hz),rfl⟩
    · rintro ⟨w,hw,rfl⟩
      refine ⟨?_,(coords_iff_scalar p _).mpr ⟨w,rfl⟩⟩
      change latticeNorm (scalar p w) = ((p*(p*n):ℕ):ℤ)
      simp only [norm_scalar,Nat.cast_mul,show latticeNorm w = (n:ℤ) from hw]
  rw [h,ncard_image_of_injective _ (scalar_inj hp)]
  rfl

theorem rational_count_once {p n : ℕ} (hp : 0<p) (hn : ¬p∣n) :
    ((rationalPart p (p*n)).ncard:ℤ) = 0 := by
  have ip : (p:ℤ)≠0 := by exact_mod_cast hp.ne'
  have empty : rationalPart p (p*n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz,hk⟩
    obtain ⟨w,rfl⟩ := (coords_iff_scalar p z).mp hk
    change latticeNorm (scalar p w) = ((p*n:ℕ):ℤ) at hz
    rw [norm_scalar,Nat.cast_mul] at hz
    have hd : (p:ℤ)∣(n:ℤ) := ⟨latticeNorm w,(mul_left_cancel₀ ip hz).symm⟩
    exact hn (by exact_mod_cast hd)
  simp [empty]

theorem kernel_union {p : ℕ} (hp : p.Prime) {s : ZMod p} (hs : root s) (n : ℕ) :
    kernelPart s (p*n) ∪ kernelPart (1-s) (p*n) = fiber (p*n) := by
  let : Fact p.Prime := ⟨hp⟩
  ext z
  constructor
  · rintro (h|h) <;> exact h.1
  · intro hz
    have h : (latticeNorm z : ZMod p)=0 := by
      rw [show latticeNorm z=((p*n:ℕ):ℤ) from hz]
      simp
    rw [norm_factor hs,mul_eq_zero] at h
    exact h.elim (fun h => Or.inl ⟨hz,h⟩) (fun h => Or.inr ⟨hz,h⟩)

theorem split_count {p : ℕ} (hp : p.Prime) (h : p%3=1) (n : ℕ) :
    count (p*n) + (rationalPart p (p*n)).ncard = 2*count n := by
  obtain ⟨s,hs,ne⟩ := split_root hp h
  have cap : kernelPart s (p*n) ∩ kernelPart (1-s) (p*n) = rationalPart p (p*n) := by
    ext z
    change (_ ∧ _) ∧ (_ ∧ _) ↔ _ ∧ _
    rw [← coords_iff_both hp ne z]
    tauto
  have fin (t : ZMod p) : (kernelPart t (p*n)).Finite := (fiber_finite _).subset (fun _ a => a.1)
  have eq := ncard_union_add_ncard_inter _ _ (fin s) (fin (1-s))
  rw [kernel_union hp hs,cap] at eq
  have E := congrArg (Nat.cast : ℕ → ℤ) eq
  simp only [Nat.cast_add,kernel_count hp hs,kernel_count hp (root_other hs)] at E
  change count (p*n) + _ = _ at E
  linarith only [E]

theorem ramified_count (n : ℕ) : count (3*n) = count n := by
  have hs : root (2:ZMod 3) := by unfold root; decide
  have h := kernel_union (by decide : Nat.Prime 3) hs n
  rw [show 1-(2:ZMod 3)=2 by decide,Set.union_self] at h
  have e := kernel_count (by decide : Nat.Prime 3) hs n
  rw [h] at e
  exact e

theorem inert_count {p : ℕ} (hp : p.Prime) (h : p%3=2) (n : ℕ) :
    count (p*n) = (rationalPart p (p*n)).ncard := by
  have he : fiber (p*n) = rationalPart p (p*n) := by
    ext z
    constructor
    · intro hz
      refine ⟨hz,coords_inert hp h ?_⟩
      rw [show latticeNorm z = ((p*n:ℕ):ℤ) from hz,Nat.cast_mul]
      exact dvd_mul_right _ _
    · exact fun h => h.1
  unfold count
  rw [he]

end KdVFull.Arithmetic.Hirschhorn
