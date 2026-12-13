module

public import KdVFull.Static.DirichletSimplicity
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Sequences

@[expose] public section
noncomputable section
open KdV Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace KdVFull.Static

def dirichletEigenvalues {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) : Set ℝ :=
  {ell | ∃ u : IntervalL2 L, u ≠ 0 ∧ dirichletOperatorGraph hL.le a u (ell • u)}

/-- A uniform bound on normalized eigenfunction gradients below an energy
cutoff. It is a consequence of the actual differential eigenvalue equation. -/
theorem eigenGradientCutoff {L : ℝ} (hL : 0 < L) {a u : IntervalL2 L} {ell M : ℝ}
    (he : dirichletOperatorGraph hL.le a u (ell • u)) (hu : ‖u‖ = 1) (hM : ell ≤ M) :
    ∃ d : FormDomain hL.le, formState hL.le d = u ∧ ‖d‖ ≤ 2*(M+dirichletShift a)+1 := by
  obtain ⟨d,hd,H⟩ := differentialEigenpair_weak hL he
  have hh := H d
  have hb := (shiftedDirichletBounds a d le_rfl).1
  have hdiag := shiftedBilinear_diagonal hL.le a d
  rw [← hd] at hh
  rw [shiftedBilinear_apply,hh,real_inner_self_eq_norm_sq] at hdiag
  rw [hd,hu] at hdiag hb
  change (‖d‖^2+1^2)/2 ≤ dirichletForm a d+dirichletShift a*1^2 at hb
  exact ⟨d,hd,by nlinarith [sq_nonneg (‖d‖-1/2)]⟩

/-- A compactness argument using the positive separation of mutually
orthogonal L² unit vectors shows that every lower spectral section is finite. -/
theorem dirichletEigenvalues_finite_below {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (M : ℝ) :
    (dirichletEigenvalues hL a ∩ Iic M).Finite := by
  by_contra hs
  let S := dirichletEigenvalues hL a ∩ Iic M
  let e := Set.Infinite.natEmbedding S hs
  have data (i : ℕ) : ∃ u : IntervalL2 L, dirichletOperatorGraph hL.le a u ((e i).val • u) ∧ ‖u‖ = 1 := by
    obtain ⟨u,⟨hg,hn,_⟩,_⟩ := dirichletEigenfunction_normalizedUnique hL a _ (e i).property.1
    exact ⟨u,hg,hn⟩
  choose u hu hn using data
  obtain ⟨K,hK,hbound⟩ := (formStateCompact hL.le).image_closedBall_subset_compact
    (2*(M+dirichletShift a)+1)
  have hc (i : ℕ) : u i ∈ K := by
    obtain ⟨d,hd,hb⟩ := eigenGradientCutoff hL (hu i) (hn i) (e i).property.2
    exact hbound ⟨d,mem_closedBall_zero_iff.mpr hb,hd⟩
  obtain ⟨x,_,k,hk,ht⟩ := hK.tendsto_subseq hc
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht (1/3) (by norm_num)
  let i := k N
  let j := k (N+1)
  have hij : i ≠ j := (hk (Nat.lt_succ_self N)).ne
  have he : (e i).val ≠ (e j).val := fun H => hij (e.injective (Subtype.ext H))
  have hid := eigenvalueTwoPotentialIdentity hL (hu i) (hu j)
  simp only [sub_self,zero_mul,integral_zero,neg_zero] at hid
  have ho := (mul_eq_zero.mp hid).resolve_left (sub_ne_zero.mpr he)
  have hsep := (norm_sub_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero (u i) (u j)).mpr ho
  rw [hn i,hn j,← dist_eq_norm] at hsep
  have hsmall := (dist_triangle_right (u i) (u j) x).trans_lt
    (add_lt_add (hN N le_rfl) (hN (N+1) (Nat.le_succ N)))
  nlinarith [dist_nonneg (x := u i) (y := u j)]

/-- Increasing enumeration of the entire actual Dirichlet spectrum.
Lean index 0 is the paper's first eigenvalue. -/
def dirichletEigenvalueOrder {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) :
    ℕ ≃o dirichletEigenvalues hL a := by
  let S := dirichletEigenvalues hL a
  let rank := fun e : S => (S ∩ Iio e.val).ncard
  have hr : StrictMono rank := by
    intro x y h
    have sub : S ∩ Iio x.val ⊂ S ∩ Iio y.val := by
      refine ⟨inter_subset_inter_right S (Iio_subset_Iio h.le),?_⟩
      intro hbad
      have hx := hbad (show x.val ∈ S ∩ Iio y.val from ⟨x.property,h⟩)
      exact (lt_irrefl x.val) hx.2
    exact ncard_lt_ncard sub ((dirichletEigenvalues_finite_below hL a y.val).subset
      (inter_subset_inter_right S Iio_subset_Iic_self))
  have : Infinite S := (dirichletOperator_infiniteEigenvalues hL a).to_subtype
  have : Infinite (range rank) := (infinite_range_of_injective hr.injective).to_subtype
  exact (Nat.Subtype.orderIsoOfNat (range rank)).trans (hr.orderIso rank).symm

theorem orderedEigenfunction {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (j : ℕ) :
    let ell := (dirichletEigenvalueOrder hL a j).val
    ∃! z : IntervalL2 L, dirichletOperatorGraph hL.le a z (ell • z) ∧ ‖z‖ = 1 ∧
      ∃ P : DirichletEigenProfile a z ell, 0 < deriv P.value 0 :=
  dirichletEigenfunction_normalizedUnique hL a _ (dirichletEigenvalueOrder hL a j).property

end KdVFull.Static
