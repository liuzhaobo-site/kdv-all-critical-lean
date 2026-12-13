module

public import KdVFull.Static.DirichletCompact
public import KdV.Control.SpaceTimeProduct
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section
noncomputable section
open KdV MeasureTheory Set
open scoped RealInnerProductSpace
namespace KdVFull.Static

def dirichletShift {L : ℝ} (a : IntervalL2 L) : ℝ := 1+L*‖a‖^2/2

/-- Multiplication of the continuous Dirichlet state by an L² potential. -/
def potentialTimesState {L : ℝ} (hL : 0 ≤ L) (a : IntervalL2 L) :
    FormDomain hL →L[ℝ] IntervalL2 L :=
  ((spatialProductCLM hL).flip a).comp (rightTraceCLM hL).ker.subtypeL

theorem potentialTimesState_ae {L : ℝ} (hL : 0 ≤ L) (a : IntervalL2 L) (g : FormDomain hL) :
    ⇑(potentialTimesState hL a g) =ᵐ[intervalMeasure L] fun x => formState hL g x * a x :=
  primitiveProduct_ae hL _ _

/-- The bounded bilinear form associated with -d²/dx² - a + c on H¹₀. -/
def shiftedBilinear {L : ℝ} (hL : 0 ≤ L) (a : IntervalL2 L) :
    FormDomain hL →L[ℝ] FormDomain hL →L[ℝ] ℝ :=
  innerSL ℝ - (innerSL ℝ).bilinearComp (potentialTimesState hL a) (formState hL) +
    dirichletShift a • (innerSL ℝ).bilinearComp (formState hL) (formState hL)

theorem shiftedBilinear_apply {L : ℝ} (hL : 0 ≤ L) (a : IntervalL2 L) (g h : FormDomain hL) :
    shiftedBilinear hL a g h = ⟪g,h⟫ - ⟪potentialTimesState hL a g,formState hL h⟫ +
      dirichletShift a * ⟪formState hL g,formState hL h⟫ := rfl

theorem shiftedBilinear_diagonal {L : ℝ} (hL : 0 ≤ L) (a : IntervalL2 L) (g : FormDomain hL) :
    shiftedBilinear hL a g g = dirichletForm a g + dirichletShift a * ‖formState hL g‖^2 := by
  rw [shiftedBilinear_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  unfold dirichletForm
  congr 2
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [potentialTimesState_ae hL a g] with x hx
  rw [Real.inner_apply,hx]
  ring

theorem shiftedBilinear_symmetric {L : ℝ} (hL : 0 ≤ L) (a : IntervalL2 L) (g h : FormDomain hL) :
    shiftedBilinear hL a g h = shiftedBilinear hL a h g := by
  rw [shiftedBilinear_apply,shiftedBilinear_apply,real_inner_comm g h,
    real_inner_comm (formState hL g) (formState hL h)]
  congr 2
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [potentialTimesState_ae hL a g,potentialTimesState_ae hL a h] with x hg hh
  rw [Real.inner_apply,Real.inner_apply,hg,hh]
  ring

theorem shiftedBilinear_coercive {L : ℝ} (hL : 0 ≤ L) (a : IntervalL2 L) :
    IsCoercive (shiftedBilinear hL a) := by
  refine ⟨1/2,by norm_num,?_⟩
  intro g
  rw [shiftedBilinear_diagonal]
  have he := (shiftedDirichletBounds a g le_rfl).1
  change 1/2 * ‖g.val‖ * ‖g.val‖ ≤ _
  unfold dirichletShift
  nlinarith [sq_nonneg ‖formState hL g‖]

def dirichletSolutionGradient {L : ℝ} (hL : 0 ≤ L) (a : IntervalL2 L) :
    IntervalL2 L →L[ℝ] FormDomain hL :=
  (shiftedBilinear_coercive hL a).continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    (formState hL).adjoint

/-- Actual shifted variational inverse with values in L²(0,L). -/
def dirichletResolvent {L : ℝ} (hL : 0 ≤ L) (a : IntervalL2 L) :
    IntervalL2 L →L[ℝ] IntervalL2 L :=
  (formState hL).comp (dirichletSolutionGradient hL a)

theorem dirichletResolvent_weak {L : ℝ} (hL : 0 ≤ L) (a f : IntervalL2 L) (v : FormDomain hL) :
    shiftedBilinear hL a (dirichletSolutionGradient hL a f) v = ⟪f,formState hL v⟫ := by
  rw [← (shiftedBilinear_coercive hL a).continuousLinearEquivOfBilin_apply]
  change ⟪(shiftedBilinear_coercive hL a).continuousLinearEquivOfBilin
    ((shiftedBilinear_coercive hL a).continuousLinearEquivOfBilin.symm ((formState hL).adjoint f)),v⟫ = _
  rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearMap.adjoint_inner_left]

theorem dirichletResolvent_unique {L : ℝ} (hL : 0 ≤ L) (a f : IntervalL2 L) (u : FormDomain hL)
    (hu : ∀ v, shiftedBilinear hL a u v = ⟪f,formState hL v⟫) :
    u = dirichletSolutionGradient hL a f := by
  apply (shiftedBilinear_coercive hL a).continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro v
  rw [IsCoercive.continuousLinearEquivOfBilin_apply,IsCoercive.continuousLinearEquivOfBilin_apply,
    hu,dirichletResolvent_weak]

theorem dirichletResolvent_compact {L : ℝ} (hL : 0 ≤ L) (a : IntervalL2 L) :
    IsCompactOperator (dirichletResolvent hL a) :=
  (formStateCompact hL).comp_clm _

theorem dirichletResolvent_symmetric {L : ℝ} (hL : 0 ≤ L) (a : IntervalL2 L) :
    (dirichletResolvent hL a).toLinearMap.IsSymmetric := by
  intro f k
  change ⟪formState hL (dirichletSolutionGradient hL a f),k⟫ =
    ⟪f,formState hL (dirichletSolutionGradient hL a k)⟫
  rw [real_inner_comm k (formState hL (dirichletSolutionGradient hL a f)),
    ← dirichletResolvent_weak hL a k,← dirichletResolvent_weak hL a f]
  exact shiftedBilinear_symmetric hL a _ _

theorem dirichletResolvent_selfAdjoint {L : ℝ} (hL : 0 ≤ L) (a : IntervalL2 L) :
    IsSelfAdjoint (dirichletResolvent hL a) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (dirichletResolvent_symmetric hL a)

theorem dirichletResolvent_eigenspaces_total {L : ℝ} (hL : 0 ≤ L) (a : IntervalL2 L) :
    (⨆ μ : ℝ, Module.End.eigenspace (dirichletResolvent hL a).toLinearMap μ)ᗮ = ⊥ :=
  ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    (dirichletResolvent_compact hL a) (dirichletResolvent_symmetric hL a)

theorem dirichletResolvent_finiteEigenspaces {L μ : ℝ} (hL : 0 ≤ L) (a : IntervalL2 L) (hμ : μ ≠ 0) :
    FiniteDimensional ℝ (Module.End.eigenspace (dirichletResolvent hL a).toLinearMap μ) :=
  ContinuousLinearMap.finite_dimensional_eigenspace (dirichletResolvent_compact hL a) μ hμ

end KdVFull.Static
