module
public import KdVFull.Literature.LargeTimeQuadraticProjection

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
open Set KdV
namespace KdVFull.Literature.LargeTime

variable {L T : ℝ}

/-- A classical time jet for a returning linear orbit. Spatial derivatives
up to order two commute with time differentiation on the closed segment. -/
structure CompactAiryJet (L T : ℝ) where
  Y : ℕ → Moment.ClassicalField L
  next : ∀ n t x, x ∈ uIcc 0 L → (Y n).dt t x=(Y (n+1)).val t x
  nextX : ∀ n t x, x ∈ uIcc 0 L →
    HasDerivAt (fun s => (Y n).dx s x) ((Y (n+1)).dx t x) t
  nextXX : ∀ n t x, x ∈ uIcc 0 L →
    HasDerivAt (fun s => (Y n).dxx s x) ((Y (n+1)).dxx t x) t
  jointX : ∀ n, Continuous (Function.uncurry (Y n).dx)
  jointXX : ∀ n, Continuous (Function.uncurry (Y n).dxx)
  equation : ∀ n t x, x ∈ uIcc 0 L → (Y (n+1)).val t x+(Y n).dx t x+(Y n).dxxx t x=0
  boundary : ∀ n t, (Y n).val t 0=0 ∧ (Y n).val t L=0
  quiet : ∀ n t, t≤0 ∨ T≤t → ∀ x ∈ uIcc 0 L, (Y n).val t x=0
  nonzero : ∃ t ∈ Icc 0 T, ∃ x ∈ Icc 0 L, (Y 0).val t x≠0

namespace CompactAiryJet
variable (J : CompactAiryJet L T)

def primitiveField : Moment.ClassicalField L where
  val t x := (J.Y 0).val t x+(J.Y 0).dxx t x-(J.Y 1).dx t x
  dt t x := (J.Y 1).val t x+(J.Y 1).dxx t x-(J.Y 2).dx t x
  dx t x := -(J.Y 1).val t x-(J.Y 1).dxx t x
  dxx := (J.Y 2).val
  dxxx := (J.Y 2).dx
  time t x hx := by
    exact (((J.next 0 t x hx) ▸ (J.Y 0).time t x hx).add (J.nextXX 0 t x hx)).sub (J.nextX 1 t x hx)
  space t x hx := by
    have d (n) := (J.Y n).space t x hx
    refine ⟨?_,?_,(d 2).1⟩
    · convert (((d 0).1.add (d 0).2.2).sub (d 1).2.1) using 1
      linarith only [J.equation 0 t x hx]
    · convert ((d 1).1.neg.sub (d 1).2.2) using 1
      linarith only [J.equation 1 t x hx]
  cont := ((J.Y 0).cont.add (J.jointXX 0)).sub (J.jointX 1)
  contT := ((J.Y 1).cont.add (J.jointXX 1)).sub (J.jointX 2)
  contX t := ((J.Y 1).cont.neg.sub (J.jointXX 1)).comp
    (f:=fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id)
  contXXX := (J.Y 2).contX

def primitiveSlope : Moment.ClassicalField L where
  val t x := -(J.Y 1).val t x-(J.Y 1).dxx t x
  dt t x := -(J.Y 2).val t x-(J.Y 2).dxx t x
  dx := (J.Y 2).val
  dxx := (J.Y 2).dx
  dxxx := (J.Y 2).dxx
  time t x hx := (((J.next 1 t x hx) ▸ (J.Y 1).time t x hx).neg).sub (J.nextXX 1 t x hx)
  space t x hx := by
    have d (n) := (J.Y n).space t x hx
    refine ⟨?_,(d 2).1,(d 2).2.1⟩
    convert ((d 1).1.neg.sub (d 1).2.2) using 1
    linarith only [J.equation 1 t x hx]
  cont := (J.Y 1).cont.neg.sub (J.jointXX 1)
  contT := (J.Y 2).cont.neg.sub (J.jointXX 2)
  contX t := (J.Y 2).cont.comp (f:=fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id)
  contXXX t := (J.jointXX 2).comp (f:=fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id)

/-- The physical orbit α=3γₜₜ has spatial primitive h=γ+γₓₓ−γₜₓ,
and hₓ=−γₜ−γₜₓₓ. The lifted pair has homogeneous Airy dynamics. -/
def profile : AiryProfile L T where
  h := J.primitiveField
  v := J.primitiveSlope
  vx_cont := (J.Y 2).cont
  link := fun _ _ _ _ => rfl
  airy := by
    intro t ht x hx
    dsimp [primitiveField,primitiveSlope]
    constructor <;> ring
  boundary t _ := J.boundary 2 t

private theorem zeroDerivative {a b : ℝ → ℝ} (hL : 0<L)
    (d : ∀ x ∈ uIcc 0 L, HasDerivAt a (b x) x)
    (zero : ∀ x ∈ uIcc 0 L, a x=0) : ∀ x ∈ uIcc 0 L, b x=0 := by
  rw [uIcc_of_le hL.le] at *
  intro x hx
  have de := (d x hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL x hx)
  have zz : EqOn a (Function.const ℝ 0) (Icc 0 L) := fun t ht => zero t ht
  rw [derivWithin_congr zz (zz hx),derivWithin_const] at de
  exact de.symm

theorem profile_quiet (hL : 0<L) (t : ℝ) (ht : t≤0 ∨ T≤t) (x : ℝ) (hx : x∈uIcc 0 L) :
    J.profile.h.val t x=0 ∧ J.profile.v.val t x=0 := by
  have z (n) := J.quiet n t ht
  have dx (n) := zeroDerivative hL (fun w hw => ((J.Y n).space t w hw).1) (z n)
  have dxx (n) := zeroDerivative hL (fun w hw => ((J.Y n).space t w hw).2.1) (dx n)
  simp [profile,primitiveField,primitiveSlope,z 0 x hx,z 1 x hx,dx 1 x hx,dxx 0 x hx,dxx 1 x hx]

theorem profile_nonzero (hL : 0<L) :
    ∃ t ∈ Icc 0 T, ∃ x ∈ Icc 0 L, J.profile.h.val t x≠0 := by
  by_contra! vanish
  obtain ⟨t,ht,x,hx,nz⟩ := J.nonzero
  have hx' : x∈uIcc 0 L := uIcc_of_le hL.le ▸ hx
  have z2 (s : ℝ) : (J.Y 2).val s x=0 := by
    by_cases hs : s∈Icc 0 T
    · have z := fun y (hy : y∈uIcc 0 L) => vanish s hs y (uIcc_of_le hL.le ▸ hy)
      have dx := zeroDerivative hL (fun y hy => (J.profile.h.space s y hy).1) z
      exact zeroDerivative hL (fun y hy => (J.profile.h.space s y hy).2.1) dx x hx'
    · exact J.quiet 2 s (by rcases lt_or_ge s 0 with e|e; exact Or.inl e.le; exact Or.inr (le_of_not_ge (fun k => hs ⟨e,k⟩))) x hx'
  have descend (n : ℕ) (Z : ∀ s, (J.Y (n+1)).val s x=0) : ∀ s, (J.Y n).val s x=0 := by
    have d (s : ℝ) : HasDerivAt (fun v => (J.Y n).val v x) 0 s := by
      rw [← Z s,← J.next n s x hx']
      exact (J.Y n).time s x hx'
    intro s
    exact (is_const_of_deriv_eq_zero (fun v => (d v).differentiableAt) (fun v => (d v).deriv) s 0).trans
      (J.quiet n 0 (Or.inl le_rfl) x hx')
  exact nz (descend 0 (descend 1 z2) t)

end CompactAiryJet
end KdVFull.Literature.LargeTime
