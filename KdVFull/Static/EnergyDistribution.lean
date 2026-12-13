module
public import KdV.Control.EnergyTimeRegularity
public import KdV.Control.NonlinearNeumann

@[expose] public section
noncomputable section
open Set MeasureTheory KdV
open scoped ContDiff
namespace KdVFull.Static

abbrev SpatialL1 (L : ℝ) := Lp ℝ 1 (intervalMeasure L)

/-- The energy class as a condition on an arbitrary time representative.
Both homogeneous Dirichlet traces are encoded by the primitive of the
spatial weak derivative. No right Neumann input occurs here. -/
def EnergyTrajectory (L T : ℝ) (y : ℝ → IntervalL2 L) : Prop :=
  ContinuousOn y (Icc 0 T) ∧ ∃ p : ℝ → IntervalL2 L,
    MemLp p 2 (intervalMeasure T) ∧ ∀ᵐ t ∂intervalMeasure T, DirichletSlice L (y t) (p t)

theorem energyTrajectory_iff {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (y : ℝ → IntervalL2 L) :
    EnergyTrajectory L T y ↔ ∃ Y : EnergyBanach hL hT, EqOn y (energyCurve Y) (Icc 0 T) := by
  constructor
  · rintro ⟨cy,p,mp,hp⟩
    let f : OnSegment T (IntervalL2 L) := ⟨_,continuousOn_iff_continuous_domRestrict.mp cy⟩
    let A : EnergyPair L T := (f,mp.toLp p)
    have eq (t : ℝ) (ht : t ∈ Icc 0 T) : flattenProfile hT f t = y t := by
      dsimp [flattenProfile,f]
      rw [projIcc_of_mem hT ht]
    have mem : A ∈ (energyConstraints hL hT).ker := by
      apply (energyPair_iff hL hT A).mpr
      filter_upwards [hp,mp.coeFn_toLp,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t hd he ht
      change DirichletSlice L (flattenProfile hT f t) ((mp.toLp p) t)
      rw [eq t (Ioo_subset_Icc_self ht),he]
      exact hd
    exact ⟨⟨A,mem⟩,fun t ht => (eq t ht).symm⟩
  · rintro ⟨Y,eq⟩
    refine ⟨(energyCurve_continuous Y).continuousOn.congr eq, Y.val.2,Lp.memLp _,?_⟩
    filter_upwards [(energyPair_iff hL hT Y.val).mp Y.property,
      ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hi
    rw [eq (Ioo_subset_Icc_self hi)]
    exact ht

def InteriorTest (L T : ℝ) (φ : SpaceTimeField) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ioo 0 T ×ˢ Ioo 0 L

def testAiry (φ : SpaceTimeField) (t x : ℝ) :=
  deriv (fun s => φ (s,x)) t + deriv (fun z => φ (t,z)) x +
    iteratedDeriv 3 (fun z => φ (t,z)) x

/-- Distribution form of u_t+u_x+u_xxx+∂x(βu²)=∂xG on the open rectangle. -/
def DistributionLaw (L T β : ℝ) (u : ℝ → IntervalL2 L) (G : ℝ → SpatialL1 L) : Prop :=
  ∀ φ, InteriorTest L T φ →
    (∫ t, ∫ x, u t x * testAiry φ t x +
      (β*(u t x)^2 - G t x) * deriv (fun z => φ (t,z)) x
        ∂intervalMeasure L ∂intervalMeasure T) = 0

def DistributionKdV (L T : ℝ) (y : ℝ → IntervalL2 L) : Prop :=
  EnergyTrajectory L T y ∧ DistributionLaw L T (1/2) y 0

theorem EnergyTrajectory.smul {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    {y : ℝ → IntervalL2 L} (hy : EnergyTrajectory L T y) (c : ℝ) :
    EnergyTrajectory L T (fun t => c • y t) := by
  obtain ⟨Y,he⟩ := (energyTrajectory_iff hL hT y).mp hy
  apply (energyTrajectory_iff hL hT _).mpr
  exact ⟨c • Y,fun t ht => congrArg (fun v => c • v) (he ht)⟩

/-- The full conservative weak equation rescales with an arbitrary L¹
spatial flux, including the cubic comparison, on every finite rectangle. -/
theorem weak_kdv_rescaling {L T : ℝ} {y : ℝ → IntervalL2 L} {F : ℝ → SpatialL1 L}
    (law : DistributionLaw L T (1/2) y F) :
    DistributionLaw L T 3 (fun t => (6:ℝ)⁻¹ • y t) (fun t => (6:ℝ)⁻¹ • F t) := by
  intro φ hφ
  have J := law φ hφ
  calc
    _ = (6:ℝ)⁻¹ * (∫ t, ∫ x, y t x*testAiry φ t x +
        ((1/2:ℝ)*(y t x)^2 - F t x)*deriv (fun z => φ (t,z)) x
        ∂intervalMeasure L ∂intervalMeasure T) := by
      rw [← integral_const_mul]
      apply integral_congr_ae (ae_of_all _ _)
      intro t
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul (6:ℝ)⁻¹ (y t),Lp.coeFn_smul (6:ℝ)⁻¹ (F t)] with x hy hf
      change ((6:ℝ)⁻¹ • y t) x = (6:ℝ)⁻¹ * y t x at hy
      change ((6:ℝ)⁻¹ • F t) x = (6:ℝ)⁻¹ * F t x at hf
      rw [hy,hf]
      ring
    _ = 0 := by rw [J,mul_zero]

theorem unforced_potential_of_distribution {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    {y : ℝ → IntervalL2 L} (hy : DistributionKdV L T y) :
    let a := fun t => (6:ℝ)⁻¹ • y t
    EnergyTrajectory L T a ∧ DistributionLaw L T 3 a 0 :=
  ⟨hy.1.smul hL hT _,by
    change DistributionLaw L T 3 _ (fun _ => 0)
    simpa using weak_kdv_rescaling hy.2⟩

end KdVFull.Static
