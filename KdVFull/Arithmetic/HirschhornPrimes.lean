module
public import KdVFull.Arithmetic.HirschhornLattice

@[expose] public section
noncomputable section
namespace KdVFull.Arithmetic.Hirschhorn
open KdVFull.Arithmetic

def eval {p : ℕ} (s : ZMod p) (z : Point) := (z.1 : ZMod p)+s*z.2
def root {p : ℕ} (s : ZMod p) := s^2-s+1=0

theorem eval_times {p : ℕ} {s : ZMod p} (hs : root s) (z w : Point) :
    eval s (times z w) = eval s z*eval s w := by
  unfold root at hs
  unfold eval times
  push_cast
  linear_combination -(z.2:ZMod p)*w.2*hs

theorem norm_factor {p : ℕ} {s : ZMod p} (hs : root s) (z : Point) :
    (latticeNorm z : ZMod p) = eval s z*eval (1-s) z := by
  unfold root at hs
  unfold latticeNorm eval
  push_cast
  linear_combination (z.2:ZMod p)^2*hs

theorem root_other {p : ℕ} {s : ZMod p} (hs : root s) : root (1-s) := by
  unfold root at *
  linear_combination hs

theorem kernel_generator {p : ℕ} (hp : p.Prime) {s : ZMod p} (hs : root s) :
    ∃ g : Point, latticeNorm g=(p:ℤ) ∧ ∀ z, eval s z=0 ↔ ∃ q, z=times g q := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have P (z : Point) (hz : eval s z=0) : (p:ℤ) ∣ latticeNorm z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    rw [norm_factor hs,hz,zero_mul]
  let v : Point := ((p:ℤ),0)
  have ev : eval s v=0 := by simp [v,eval]
  have nv : latticeNorm v=(p:ℤ)^2 := by simp [v,latticeNorm]
  have ip : (0:ℤ)<p := by exact_mod_cast hp.pos
  have ip' : (1:ℤ)<p := by exact_mod_cast hp.one_lt
  let Good := fun n : ℕ => ∃ z : Point, eval s z=0 ∧ latticeNorm z=(n:ℤ) ∧ 0<n
  have ex : ∃ n, Good n := ⟨p^2,v,ev,by simpa using nv,pow_pos hp.pos _⟩
  let n := Nat.find ex
  obtain ⟨g,eg,ng,hn⟩ := Nat.find_spec ex
  change latticeNorm g = (n:ℤ) at ng
  change 0<n at hn
  have hg : 0<latticeNorm g := by rw [ng]; exact_mod_cast hn
  have minimal (z : Point) (ez : eval s z=0) (pos : 0<latticeNorm z) : latticeNorm g ≤ latticeNorm z := by
    have hz : Good (latticeNorm z).toNat := ⟨z,ez,(Int.toNat_of_nonneg pos.le).symm,by omega⟩
    have H := Nat.find_min' ex hz
    change n ≤ _ at H
    omega
  have divides (z : Point) (ez : eval s z=0) : ∃ q, z=times g q := by
    obtain ⟨q,hr⟩ := division z g hg
    have ek : eval s (z-times g q)=0 := by
      have sub (a b : Point) : eval s (a-b)=eval s a-eval s b := by
        rcases a with ⟨a₁,a₂⟩
        rcases b with ⟨b₁,b₂⟩
        simp [eval]; ring
      rw [sub,eval_times hs,eg,ez]; ring
    by_cases hz : latticeNorm (z-times g q)=0
    · exact ⟨q,sub_eq_zero.mp ((norm_zero _).mp hz)⟩
    exact False.elim ((not_le_of_gt hr) (minimal _ ek (lt_of_le_of_ne (norm_nonnegative _) (Ne.symm hz))))
  have hd : n ∣ p^2 := by
    obtain ⟨q,hq⟩ := divides v ev
    have H := congrArg latticeNorm hq
    rw [nv,norm_times,ng] at H
    refine ⟨(latticeNorm q).toNat,?_⟩
    exact_mod_cast (show (p:ℤ)^2=(n:ℤ)*↑(latticeNorm q).toNat by rw [Int.toNat_of_nonneg (norm_nonnegative _)]; exact H)
  have lo : p ∣ n := by
    have h := P g eg
    rw [ng] at h
    exact_mod_cast h
  let w : Point := ((s.val:ℤ),-1)
  have ew : eval s w=0 := by simp [w,eval]
  have nonz : 0<latticeNorm w := lt_of_le_of_ne (norm_nonnegative _) (by
    intro h
    have e := (norm_zero _).mp h.symm
    simp [w] at e)
  have hi : latticeNorm w < (p:ℤ)^2 := by
    have hl : (s.val:ℤ)<p := by exact_mod_cast s.val_lt
    have hn' : (0:ℤ) ≤ s.val := by positivity
    have H := mul_self_le_mul_self hn' (show (s.val:ℤ) ≤ p-1 by omega)
    change (s.val:ℤ)^2+s.val*(-1)+(-1)^2 < (p:ℤ)^2
    nlinarith only [H,hn',ip']
  have hn' : n < p^2 := by
    have he := (minimal w ew nonz).trans_lt hi
    rw [ng] at he
    exact_mod_cast he
  obtain ⟨j,hj,hpow⟩ := (Nat.dvd_prime_pow hp).mp hd
  have np : n=p := by
    interval_cases j
    · simp_all [hp.not_dvd_one]
    · simpa using hpow
    · omega
  exact ⟨g,ng.trans (by rw [np]),fun z => ⟨divides z,by rintro ⟨q,rfl⟩; rw [eval_times hs,eg,zero_mul]⟩⟩

end KdVFull.Arithmetic.Hirschhorn
