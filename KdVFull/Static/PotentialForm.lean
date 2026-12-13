module

public import KdV.Control.Primitive
public import KdV.Operator.SobolevDomain
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory KdV
open scoped RealInnerProductSpace
namespace KdVFull.Static

/-- The Dirichlet form domain is parametrized by its L² weak derivative.
Its primitive has zero traces at both ends exactly on this closed kernel. -/
abbrev FormDomain {L : ℝ} (hL : 0 ≤ L) := (rightTraceCLM hL).ker

def formState {L : ℝ} (hL : 0 ≤ L) : FormDomain hL →L[ℝ] IntervalL2 L :=
  (primitiveCLM hL).comp (rightTraceCLM hL).ker.subtypeL

theorem formState_dirichlet {L : ℝ} {hL : 0 ≤ L} (g : FormDomain hL) :
    DirichletSlice L (formState hL g) g.val :=
  (dirichletSlice_iff hL _ _).mpr ⟨rfl,g.property⟩

/-- Every pair in the actual weak-slice form domain occurs in the parametrization. -/
theorem formState_surjectiveOnSlices {L : ℝ} (hL : 0 ≤ L) {v g : IntervalL2 L}
    (hv : DirichletSlice L v g) :
    ∃ d : FormDomain hL, formState hL d = v ∧ d.val = g := by
  obtain ⟨h1,h2⟩ := (dirichletSlice_iff hL v g).mp hv
  exact ⟨⟨g,h2⟩, h1.symm,rfl⟩

theorem formState_injective {L : ℝ} (hL : 0 < L) : Function.Injective (formState hL.le) := by
  intro g h heq
  have weak (d : FormDomain hL.le) : HasIntervalWeakDeriv L (formState hL.le d) d.val := by
    apply (weakDeriv_iff_primitive hL (Lp.memLp _) (Lp.memLp _)).mpr
    exact ⟨0,(formState_dirichlet d).1.mono (fun x hx => by simpa [weakPrimitive] using hx)⟩
  have wg := weak g
  rw [heq] at wg
  exact Subtype.ext (Lp.ext (wg.unique (Lp.memLp _) (Lp.memLp _) (weak h)))

def potentialEnergy {L : ℝ} (a v : IntervalL2 L) :=
  ∫ x, a x * (v x)^2 ∂intervalMeasure L

def dirichletForm {L : ℝ} {hL : 0 ≤ L} (a : IntervalL2 L) (g : FormDomain hL) :=
  ‖g.val‖^2 - potentialEnergy a (formState hL g)

/-- Multiplication by v² defines a bounded linear functional of the real L²
potential. Its operator bound uses only the two actual Sobolev norms. -/
theorem potentialFunctional {L : ℝ} {v g : IntervalL2 L} (hv : DirichletSlice L v g) :
    ∃ F : IntervalL2 L →L[ℝ] ℝ,
      (∀ a, F a = potentialEnergy a v) ∧ ‖F‖ ≤ Real.sqrt L*‖g‖*‖v‖ := by
  obtain ⟨m,hm⟩ := weak_slice_product hv v
  refine ⟨innerSL ℝ m.toLp,?_,?_⟩
  · intro a
    rw [innerSL_apply_apply,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [m.coeFn_toLp] with x hx
    rw [Real.inner_apply,hx]
    ring
  · simpa only [innerSL_apply_norm] using hm

theorem potentialIntegrable {L : ℝ} {v g : IntervalL2 L} (hv : DirichletSlice L v g)
    (a : IntervalL2 L) : Integrable (fun x => a x * (v x)^2) (intervalMeasure L) := by
  obtain ⟨m,_⟩ := weak_slice_product hv v
  rw [show (fun x => a x*(v x)^2) = ((⇑a) * fun x => v x*v x) by
    funext x
    simp [pow_two]]
  exact (Lp.memLp a).integrable_mul m

theorem potentialEnergy_bound {L : ℝ} {v g : IntervalL2 L} (hv : DirichletSlice L v g)
    (a : IntervalL2 L) : |potentialEnergy a v| ≤ Real.sqrt L*‖a‖*‖g‖*‖v‖ := by
  obtain ⟨F,hF,hn⟩ := potentialFunctional hv
  rw [← hF]
  exact ((F.le_opNorm a).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg a))).trans_eq (by ring)

/-- Infinitesimal form bound with explicit length and potential dependence. -/
theorem potentialInfinitesimalBound {L : ℝ} (hL : 0 ≤ L) {v g : IntervalL2 L}
    (hv : DirichletSlice L v g) (a : IntervalL2 L) {ε : ℝ} (hε : 0 < ε) :
    |potentialEnergy a v| ≤ ε*‖g‖^2 + (L*‖a‖^2/(4*ε))*‖v‖^2 := by
  apply (potentialEnergy_bound hv a).trans
  have hroot : (Real.sqrt L*‖a‖*‖v‖)^2 = L*‖a‖^2*‖v‖^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hL]
  have he : 0 < 4*ε := by linarith
  have hy : Real.sqrt L*‖a‖*‖g‖*‖v‖ - ε*‖g‖^2 ≤ (Real.sqrt L*‖a‖*‖v‖)^2/(4*ε) := by
    apply (le_div_iff₀ he).mpr
    nlinarith [sq_nonneg (2*ε*‖g‖ - Real.sqrt L*‖a‖*‖v‖)]
  rw [hroot,show L*‖a‖^2*‖v‖^2/(4*ε) = L*‖a‖^2/(4*ε)*‖v‖^2 by ring] at hy
  linarith

/-- Uniform equivalence of the shifted Dirichlet form and the H¹ norm on
the L² ball of radius R. The constants work for every potential on that ball. -/
theorem shiftedDirichletBounds {L : ℝ} {hL : 0 ≤ L} (a : IntervalL2 L)
    (g : FormDomain hL) {R : ℝ} (hR : ‖a‖ ≤ R) :
    let v := formState hL g
    (‖g.val‖^2+‖v‖^2)/2 ≤ dirichletForm a g+(1+L*R^2/2)*‖v‖^2 ∧
      dirichletForm a g+(1+L*R^2/2)*‖v‖^2 ≤
        (2+L*R^2)*(‖g.val‖^2+‖v‖^2) := by
  dsimp only
  let v := formState hL g
  have he := potentialInfinitesimalBound hL (formState_dirichlet g) a (ε := 1/2) (by norm_num)
  norm_num at he
  have hR2 : ‖a‖^2 ≤ R^2 := pow_le_pow_left₀ (norm_nonneg a) hR 2
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR2 hL) (sq_nonneg ‖v‖)
  change |potentialEnergy a v| ≤ _ at he
  change _ ≤ (‖g.val‖^2-potentialEnergy a v) + _ ∧
    (‖g.val‖^2-potentialEnergy a v) + _ ≤ _
  dsimp only [v] at *
  constructor <;> nlinarith [le_abs_self (potentialEnergy a (formState hL g)),
    neg_le_abs (potentialEnergy a (formState hL g)), sq_nonneg ‖g.val‖,
    sq_nonneg ‖formState hL g‖, mul_nonneg (mul_nonneg hL (sq_nonneg R)) (sq_nonneg ‖g.val‖)]

theorem formDifference {L : ℝ} {hL : 0 ≤ L} (a b : IntervalL2 L) (g : FormDomain hL) :
    |dirichletForm a g - dirichletForm b g| ≤
      Real.sqrt L*‖a-b‖*‖g.val‖*‖formState hL g‖ := by
  obtain ⟨F,hF,_⟩ := potentialFunctional (formState_dirichlet g)
  have hp := potentialEnergy_bound (formState_dirichlet g) (a-b)
  simp only [dirichletForm, ← hF, map_sub] at hp ⊢
  rw [show ‖g.val‖^2-F a-(‖g.val‖^2-F b) = -(F a-F b) by ring,abs_neg]
  exact hp

/-- A nonempty L²-unit sphere in a j-dimensional subspace of the Dirichlet
form domain. Normalization uses the state, not the derivative. -/
structure RayleighTrial {L : ℝ} (hL : 0 ≤ L) (j : ℕ) where
  space : Submodule ℝ (FormDomain hL)
  finite : FiniteDimensional ℝ space
  dimension : Module.finrank ℝ space = j
  normalized : ∃ g ∈ space, ‖formState hL g‖ = 1

def rayleighCaps {L : ℝ} (hL : 0 ≤ L) (j : ℕ) (a : IntervalL2 L) : Set ℝ :=
  {M | ∃ P : RayleighTrial hL j,
    ∀ g ∈ P.space, ‖formState hL g‖ = 1 → dirichletForm a g ≤ M}

/-- The Courant–Fischer variational level of the actual form: infimum of the
upper bounds on one j-dimensional L²-unit trial sphere. -/
def variationalLevel {L : ℝ} (hL : 0 ≤ L) (j : ℕ) (a : IntervalL2 L) :=
  sInf (rayleighCaps hL j a)

theorem capsBoundedBelow {L : ℝ} (hL : 0 ≤ L) (j : ℕ) (a : IntervalL2 L) :
    BddBelow (rayleighCaps hL j a) := by
  refine ⟨-(1+L*‖a‖^2/2),?_⟩
  rintro M ⟨P,hP⟩
  obtain ⟨g,hg,h1⟩ := P.normalized
  have he := (shiftedDirichletBounds a g le_rfl).1
  rw [h1] at he
  nlinarith [hP g hg h1,sq_nonneg ‖g.val‖]

/-- Transfer one trial bound between two potentials. No minimizer or
eigenfunction is required, even when the variational infimum is unattained. -/
theorem transferCap {L : ℝ} (hL : 0 ≤ L) {j : ℕ} {a b : IntervalL2 L} {R M : ℝ}
    (hb : ‖b‖ ≤ R) (hM : M ∈ rayleighCaps hL j b) :
    let d := Real.sqrt L*‖a-b‖
    (1+2*d)*M + d*(3+L*R^2) ∈ rayleighCaps hL j a := by
  obtain ⟨P,hP⟩ := hM
  refine ⟨P,?_⟩
  intro g hg h1
  have he := (shiftedDirichletBounds b g hb).1
  have hd := formDifference a b g
  rw [h1] at he hd
  let d := Real.sqrt L*‖a-b‖
  have hdpos : 0 ≤ d := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hder : ‖g.val‖ ≤ 2*M+(3+L*R^2) := by
    nlinarith [hP g hg h1,sq_nonneg (‖g.val‖-1/2)]
  have hm := mul_le_mul_of_nonneg_left hder hdpos
  change |dirichletForm a g-dirichletForm b g| ≤ d*‖g.val‖*1 at hd
  change dirichletForm a g ≤ (1+2*d)*M+d*(3+L*R^2)
  nlinarith [le_abs_self (dirichletForm a g-dirichletForm b g),hP g hg h1]

private theorem levelTransfer {L : ℝ} (hL : 0 ≤ L) {j : ℕ} {a b : IntervalL2 L} {R : ℝ}
    (hb : ‖b‖ ≤ R) (hne : (rayleighCaps hL j b).Nonempty) :
    let d := Real.sqrt L*‖a-b‖
    variationalLevel hL j a ≤ (1+2*d)*variationalLevel hL j b + d*(3+L*R^2) := by
  let d := Real.sqrt L*‖a-b‖
  have hd : 0 ≤ d := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hd1 : 0 < 1+2*d := by linarith
  have hh : (variationalLevel hL j a-d*(3+L*R^2))/(1+2*d) ≤ variationalLevel hL j b := by
    apply le_csInf hne
    intro m hm
    apply (div_le_iff₀ hd1).mpr
    have ht := csInf_le (capsBoundedBelow hL j a) (transferCap hL hb hm)
    change variationalLevel hL j a ≤ (1+2*d)*m+d*(3+L*R^2) at ht
    linarith
  have hfinal := (div_le_iff₀ hd1).mp hh
  dsimp only
  change variationalLevel hL j a ≤ (1+2*d)*variationalLevel hL j b+d*(3+L*R^2)
  linarith

/-- Uniform L² Lipschitz bound for the variational level on each potential
ball. The only trial input is a finite upper bound on one fixed free
j-dimensional trial sphere. No eigenvalue perturbation principle is assumed. -/
theorem variationalLevelLipschitz {L : ℝ} (hL : 0 ≤ L) {j : ℕ} {E R : ℝ}
    (hR : 0 ≤ R) (hE : E ∈ rayleighCaps hL j (0 : IntervalL2 L)) :
    ∃ K ≥ 0, ∀ a b : IntervalL2 L, ‖a‖ ≤ R → ‖b‖ ≤ R →
      |variationalLevel hL j a - variationalLevel hL j b| ≤ K*‖a-b‖ := by
  let U := |E| + Real.sqrt L*R*(2*|E|+3)
  have hu0 : 0 ≤ U := by dsimp [U]; positivity
  have hsz := Real.sqrt_nonneg L
  have hall (a : IntervalL2 L) (ha : ‖a‖ ≤ R) :
      (rayleighCaps hL j a).Nonempty ∧ variationalLevel hL j a ≤ U := by
    have hm := transferCap hL (a := a) (R := 0) (by simp) hE
    simp only [sub_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,add_zero] at hm
    refine ⟨⟨_,hm⟩,(csInf_le (capsBoundedBelow hL j a) hm).trans ?_⟩
    have h1 : 0 ≤ 1+2*(Real.sqrt L*‖a‖) := by positivity
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self E) h1
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hsz)
      (show 0 ≤ 2*|E|+3 by positivity)
    dsimp [U]
    nlinarith
  let K := Real.sqrt L*(2*U+3+L*R^2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  have hdir (a b : IntervalL2 L) (hb : ‖b‖ ≤ R) :
      variationalLevel hL j a-variationalLevel hL j b ≤ K*‖a-b‖ := by
    obtain ⟨hne,hu⟩ := hall b hb
    have ht := levelTransfer hL (a := a) hb hne
    have hprod := mul_le_mul_of_nonneg_left hu
      (mul_nonneg (Real.sqrt_nonneg L) (norm_nonneg (a-b)))
    dsimp only at ht
    dsimp only [K]
    nlinarith
  intro a b ha hb
  exact abs_sub_le_iff.mpr ⟨hdir a b hb,by simpa [norm_sub_rev b a] using hdir b a ha⟩

/-- A single finite-dimensional normalized trial already supplies a finite
free energy cap, by equivalence of norms on its image in L². -/
theorem freeCapOfTrial {L : ℝ} (hL : 0 < L) {j : ℕ} (P : RayleighTrial hL.le j) :
    (rayleighCaps hL.le j (0 : IntervalL2 L)).Nonempty := by
  let _ : FiniteDimensional ℝ P.space := P.finite
  let f : P.space →ₗ[ℝ] IntervalL2 L := (formState hL.le).toLinearMap.comp P.space.subtype
  have hinj : Function.Injective f := by
    intro u v he
    exact Subtype.ext (formState_injective hL he)
  obtain ⟨k,_,hk⟩ := (LinearMap.injective_iff_antilipschitz (𝕜 := ℝ) (E := P.space)
    (F := IntervalL2 L) f).mp hinj
  refine ⟨(k:ℝ)^2,P,?_⟩
  intro g hg h1
  have hkn := ZeroHomClass.bound_of_antilipschitz f hk (⟨g,hg⟩ : P.space)
  change ‖g.val‖ ≤ (k:ℝ)*‖formState hL.le g‖ at hkn
  rw [h1,mul_one] at hkn
  have hp := potentialEnergy_bound (formState_dirichlet g) (0 : IntervalL2 L)
  simp only [norm_zero,mul_zero,zero_mul,abs_nonpos_iff] at hp
  rw [dirichletForm,hp,sub_zero]
  exact pow_le_pow_left₀ (norm_nonneg _) hkn 2

theorem variationalLevelLipschitzOfTrial {L : ℝ} (hL : 0 < L) {j : ℕ} (P : RayleighTrial hL.le j)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ K ≥ 0, ∀ a b : IntervalL2 L, ‖a‖ ≤ R → ‖b‖ ≤ R →
      |variationalLevel hL.le j a - variationalLevel hL.le j b| ≤ K*‖a-b‖ := by
  obtain ⟨E,hE⟩ := freeCapOfTrial hL P
  exact variationalLevelLipschitz hL.le hR hE

end KdVFull.Static
