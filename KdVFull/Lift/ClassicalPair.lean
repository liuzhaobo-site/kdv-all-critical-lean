module
public import KdV.Lift.CylinderExtension

@[expose] public section

/-! Section 4. The old spatial jet is `z = 6(1-f)`. Recover both equations
of the manuscript on the closed cylinder, including its spatial endpoints. -/
namespace KdVFull.Lift

open Set KdV

noncomputable def normalize {L : ℝ} (Z : Moment.ClassicalField L) :
    Moment.ClassicalField L where
  val t x := 1 - Z.val t x / 6
  dt t x := -(Z.dt t x / 6)
  dx t x := -(Z.dx t x / 6)
  dxx t x := -(Z.dxx t x / 6)
  dxxx t x := -(Z.dxxx t x / 6)
  time t x hx := ((Z.time t x hx).div_const 6).const_sub 1
  space t x hx := by
    obtain ⟨h₁,h₂,h₃⟩ := Z.space t x hx
    exact ⟨(h₁.div_const 6).const_sub 1, (h₂.div_const 6).neg, (h₃.div_const 6).neg⟩
  cont := continuous_const.sub (Z.cont.div_const 6)
  contT := (Z.contT.div_const 6).neg
  contX t := ((Z.contX t).div_const 6).neg
  contXXX t := ((Z.contXXX t).div_const 6).neg

/-- Construction from classical KdV data on the physical closed rectangle. -/
theorem classical_pair_exists {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (Y : KdV.Lift.CylinderSource L T) :
    ∃ F : Moment.ClassicalField L,
      (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
        F.dxx t x = -(Y.y t x / 6) * F.val t x ∧
        F.dt t x = (Y.y₁ t x / 6) * F.val t x -
          (1 + 2 * (Y.y t x / 6)) * F.dx t x) ∧
      F.val T 0 = 1 ∧ F.dx T 0 = 0 := by
  let YE := Y.extend hL hT
  obtain ⟨Z,hev,hsp,h₀,h₁⟩ := KdV.Lift.classical_lift_exists hL hT.le YE
  refine ⟨normalize Z, ?_, ?_, ?_⟩
  · intro t ht x hx
    have ux : x ∈ uIcc 0 L := uIcc_of_le hL.le ▸ hx
    have hthird :=
      KdV.Lift.spatial_relation_derivative (YE.space t x hx).1 (Z.space t x ux).1
    have spatial_eq : EqOn (Z.dxx t) (fun q => (1-Z.val t q/6)*YE.y t q) (Icc 0 L) :=
      fun q hq => hsp t ht q (uIcc_of_le hL.le ▸ hq)
    have hd := hthird.hasDerivWithinAt.congr spatial_eq (spatial_eq hx)
    have hu := uniqueDiffOn_Icc hL x hx
    have hjet := ((Z.space t x ux).2.2.hasDerivWithinAt.derivWithin hu).symm.trans
      (hd.derivWithin hu)
    have hspace := spatial_eq hx
    have htime := hev t ht x ux
    have ey : YE.y t x = Y.y t x := KdV.Lift.rectExtend_eq hL hT _ ht hx
    have ey₁ : YE.y₁ t x = Y.y₁ t x := KdV.Lift.rectExtend_eq hL hT _ ht hx
    dsimp only [normalize]
    rw [ey,ey₁] at hjet
    change Z.dxx t x = (1-Z.val t x/6)*YE.y t x at hspace
    rw [ey] at hspace htime
    constructor <;> linarith only [hspace, htime, hjet]
  · simp [normalize,h₀]
  · simp [normalize,h₁]

end KdVFull.Lift
