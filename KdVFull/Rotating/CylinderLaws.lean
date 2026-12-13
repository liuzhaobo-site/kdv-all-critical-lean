module
public import KdVFull.Rotating.CylinderSlices
public import KdV.Lift.CylinderExtension

@[expose] public section
noncomputable section
open Set
namespace KdVFull.Rotating
variable {L T t : ℝ}

/-- Differentiating the spatial Lax equation at the two endpoints uses
one-sided derivatives on the actual interval. -/
theorem third_jet_on_cylinder (hL : 0 < L) (ht : t ∈ Icc 0 T)
    (Y : KdV.Lift.CylinderSource L T) (F : KdV.Moment.ClassicalField L)
    (hx : ∀ z ∈ Icc 0 L, F.dxx t z = -(Y.y t z/6)*F.val t z)
    {z : ℝ} (hz : z ∈ Icc 0 L) :
    F.dxxx t z = -(Y.y₁ t z/6)*F.val t z - (Y.y t z/6)*F.dx t z := by
  obtain ⟨df,_,dfxx⟩ := F.space t z (uIcc_of_le hL.le ▸ hz)
  have dy := (Y.space t ht z hz).1
  have d := ((dy.div_const 6).neg.mul (df.hasDerivWithinAt (s := Icc 0 L))).congr_of_mem hx hz
  have ux := uniqueDiffOn_Icc hL z hz
  have h₁ := dfxx.hasDerivWithinAt.derivWithin ux
  have h₂ := d.derivWithin ux
  rw [← h₁,h₂]
  simp only [Pi.neg_apply]
  ring

structure LaxSliceData (L T t : ℝ) where
  length_pos : 0 < L
  time_mem : t ∈ Icc 0 T
  source : KdV.Lift.CylinderSource L T
  field : KdV.Moment.ClassicalField L
  positive : ∀ z ∈ Icc 0 L, 1/2 < field.val t z
  pair : ∀ z ∈ Icc 0 L, field.dxx t z = -(source.y t z/6)*field.val t z ∧
    field.dt t z = (source.y₁ t z/6)*field.val t z-(1+2*(source.y t z/6))*field.dx t z
  right : source.y t L = 0

namespace LaxSliceData
variable (D : LaxSliceData L T t)

def u : Slice L t := Slice.lifted D.field (fun z hz => D.positive z (uIcc_of_le D.length_pos.le ▸ hz))
theorem nz (s z : ℝ) : D.u.v s z ≠ 0 := (positiveExtension_pos _).ne'
def h := D.u.hField D.nz
def b := D.u.bField D.nz
def P := D.h.primitive
def q (z : ℝ) := (D.u.asJet z).q
def qx (z : ℝ) := (D.u.asJet z).qx

theorem original_values {z : ℝ} (hz : z ∈ Icc 0 L) :
    D.u.v t z = D.field.val t z ∧ D.u.dt t z = D.field.dt t z := by
  exact ⟨positiveExtension_eq (D.positive z hz).le,by
    change deriv positiveExtension (D.field.val t z)*D.field.dt t z = _
    rw [positiveExtension_deriv (D.positive z hz),one_mul]⟩

theorem field_values (s z : ℝ) :
    D.h.v s z = 1/(D.u.v s z)^2-1 ∧ D.b.v s z = (D.u.v s z-1/D.u.v s z)^2/2 ∧
    D.P.v s z = (∫ y in L..z, 1/(D.u.v s y)^2-1) := by
  have base (y : ℝ) : D.h.v s y = 1/(D.u.v s y)^2-1 ∧
      D.b.v s y = (D.u.v s y-1/D.u.v s y)^2/2 := by
    have hn := D.nz s y
    constructor <;> dsimp [h,b,Slice.hField,Slice.bField,Slice.affine,Slice.prod,Slice.recip]
    all_goals field_simp; ring
  refine ⟨(base z).1,(base z).2,intervalIntegral.integral_congr (fun y _ => (base y).1)⟩

theorem q_cont : Continuous D.q := by
  exact continuous_const.mul (((D.field.contX t).div (D.u.cv t) (D.nz t)).pow 2)

theorem density_laws (z : ℝ) (hz : z ∈ uIcc 0 L) :
    HasDerivAt D.q (D.qx z) z ∧
    D.h.airy z = D.qx z*(1+D.h.v t z)+D.q z*D.h.x z ∧
    D.b.airy z = D.qx z*(1+D.b.v t z)+D.q z*D.b.x z := by
  have hz' : z ∈ Icc 0 L := uIcc_of_le D.length_pos.le ▸ hz
  have ⟨val,dt⟩ := D.original_values hz'
  have ⟨space,time⟩ := D.pair z hz'
  have third := third_jet_on_cylinder D.length_pos D.time_mem D.source D.field
    (fun y hy => (D.pair y hy).1) hz'
  let j := D.u.asJet z
  have h₂ : j.xx = -(D.source.y t z/6)*j.v := by
    change D.field.dxx t z = -(D.source.y t z/6)*D.u.v t z
    rwa [val]
  have h₃ : j.xxx = -(D.source.y₁ t z/6)*j.v-(D.source.y t z/6)*j.x := by
    change D.field.dxxx t z = -(D.source.y₁ t z/6)*D.u.v t z - _*D.field.dx t z
    rwa [val]
  have hτ : j.t = (D.source.y₁ t z/6)*j.v-(1+2*(D.source.y t z/6))*j.x := by
    change D.u.dt t z = (D.source.y₁ t z/6)*D.u.v t z - _*D.field.dx t z
    rwa [val,dt]
  have laws := j.reciprocal_balances _ _ (D.nz t z) h₂ h₃ hτ
  exact ⟨AiryJet.flux_derivative (D.u.represents hz) (D.nz t z), laws⟩

theorem density_endpoints {e : ℝ} (he : e=0 ∨ e=L) :
    D.q e*(1+D.h.v t e)-D.h.xx e = 0 ∧
    D.q e*(1+D.b.v t e)-D.b.xx e = 2*(D.field.dx t e)^2 := by
  have hy : D.source.y t e = 0 := he.elim (fun eq => eq ▸ D.source.left t D.time_mem)
    (fun eq => eq ▸ D.right)
  have he' : e ∈ Icc 0 L := by
    rcases he with rfl | rfl
    · exact ⟨le_rfl,D.length_pos.le⟩
    · exact ⟨D.length_pos.le,le_rfl⟩
  have h₂ := (D.pair e he').1
  rw [hy] at h₂
  let j := D.u.asJet e
  have he₀ : j.xx = 0 := by simpa [j,u,Slice.lifted,Slice.asJet] using h₂
  obtain ⟨ha,hb⟩ := j.boundary_fluxes (D.nz t e) he₀
  change j.q*(1+j.hDensity.v)-j.hDensity.xx=0 ∧ j.q*(1+j.bDensity.v)-j.bDensity.xx=2*j.x^2
  dsimp only [AiryJet.hDensity,AiryJet.bDensity,AiryJet.affineCombo]
  constructor <;> linarith only [ha,hb]

/-- All five local identities needed by moment_derivative for this same
positive continuation, including the additive constant in KP at L. -/
theorem laws (z : ℝ) (hz : z ∈ uIcc 0 L) :
    HasDerivAt D.q (D.qx z) z ∧
    D.h.airy z = D.qx z*(1+D.h.v t z)+D.q z*D.h.x z ∧
    D.b.airy z = D.qx z*(1+D.b.v t z)+D.q z*D.b.x z ∧
    D.P.airy z = D.h.v t L+D.q z*(1+D.h.v t z) ∧ D.P.x z = D.h.v t z ∧
    D.P.xx z = D.h.x z := by
  obtain ⟨dq,kh,kb⟩ := D.density_laws z hz
  refine ⟨dq,kh,kb,?_,rfl,rfl⟩
  let F := fun x => D.q x*(1+D.h.v t x)
  let rate := fun x => D.qx x*(1+D.h.v t x)+D.q x*D.h.x x
  have sub : uIcc L z ⊆ uIcc 0 L := uIcc_subset_uIcc right_mem_uIcc hz
  have df (x) (hx : x ∈ uIcc L z) : HasDerivAt F (rate x) x :=
    (D.density_laws x (sub hx)).1.mul (((D.h.space x (sub hx)).1).const_add 1)
  have hL := (D.density_endpoints (e := L) (.inr rfl)).1
  have kp := primitive_evolution L t z (hx := D.h.x) (hxx := D.h.xx) (hxxx := D.h.xxx)
    (F := F) (Fx := rate) D.h.cv D.h.contDt (fun x hx => D.h.time x (sub hx))
    (fun x hx => ⟨(D.h.space x (sub hx)).1,(D.h.space x (sub hx)).2.2,df x hx⟩)
    (fun x hx => (D.density_laws x (sub hx)).2.1) (sub_eq_zero.mp hL)
  have eq := (D.P.time z hz t).unique kp
  change D.P.dt t z + D.h.v t z+D.h.xx z = _
  rw [eq]
  dsimp [F]
  ring

end LaxSliceData
end KdVFull.Rotating
