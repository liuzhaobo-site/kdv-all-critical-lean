module

public import KdVFull.Static.CubicProfiles
public import KdV.Operator.ComplexSobolev
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open KdV Set MeasureTheory KdVFull.Static.CubicProfiles
open scoped ContDiff

namespace KdVFull.Literature.CC04

/-- Graph of Ã on complex L²(0,L), CC04 p.375. The sign and the matched
first derivatives at the two endpoints are part of the graph. -/
def operatorGraph (L : ℝ) (u a : IntervalCL2 L) : Prop :=
  ∃ v p q r : ℝ → ℂ, HasComplexH3WeakJet L v p q r ∧
    ⇑u =ᵐ[intervalMeasure L] v ∧
    (∀ᵐ t ∂intervalMeasure L, a t = -(p t+r t)) ∧
    ContinuousOn v (Icc 0 L) ∧ ContinuousOn p (Icc 0 L) ∧
    v 0 = 0 ∧ v L = 0 ∧ p 0 = p L

/-- Resolvent criterion for this unbounded operator: the graph of
(kI−Ã)⁻¹ is that of an everywhere-defined bounded complex-linear map. -/
def resolvent (L : ℝ) : Set ℂ :=
  {k | ∃ R : IntervalCL2 L →L[ℂ] IntervalCL2 L,
    ∀ u f, operatorGraph L u (k • u-f) ↔ u = R f}

def operatorSpectrum (L : ℝ) : Set ℂ := (resolvent L)ᶜ

def spectralParameter (a : ℝ) : ℂ := 2*Complex.I*(a:ℂ)*(4*(a:ℂ)^2-1)

/-- The parameter set Σ immediately preceding CC04 Lemma 11, p.377. -/
def admissibleParameters (L : ℝ) : Set ℝ :=
  {a | a ∉ Icc (-(1/Real.sqrt 3)) (1/Real.sqrt 3) ∧
    spectralParameter a ∉ operatorSpectrum L ∧ 2*spectralParameter a ∉ operatorSpectrum L}

private theorem profileContinuous (f : S) : Continuous f.val :=
  (show ContDiff ℝ ∞ f.val from f.property).continuous

private theorem profileMemLp (L : ℝ) (f : S) : MemLp f.val 2 (intervalMeasure L) := by
  apply memLp_re_im_iff.mp
  exact ⟨continuousOn_interval_memLp (Complex.continuous_re.comp (profileContinuous f)).continuousOn,
    continuousOn_interval_memLp (Complex.continuous_im.comp (profileContinuous f)).continuousOn⟩

private theorem weakComponent {L : ℝ} (hL : 0 < L) (f : S) (p : ℂ →L[ℝ] ℝ) :
    HasIntervalWeakDeriv L (fun t => p (f.val t)) (fun t => p ((D f).val t)) := by
  have hc := p.continuous.comp (profileContinuous f)
  have hdc := p.continuous.comp (profileContinuous (D f))
  apply (weakDeriv_iff_primitive hL (continuousOn_interval_memLp hc.continuousOn)
    (continuousOn_interval_memLp hdc.continuousOn)).mpr
  refine ⟨p (f.val 0),?_⟩
  filter_upwards with t
  have hd (s : ℝ) : HasDerivAt (fun x => p (f.val x)) (p ((D f).val s)) s :=
    p.hasFDerivAt.comp_hasDerivAt s ((contDiff_infty_iff_deriv.mp f.property).1 s).hasDerivAt
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => hd s) (hdc.intervalIntegrable 0 t)
  change p (f.val t) = p (f.val 0) + ∫ x in 0..t, p ((D f).val x)
  linarith

theorem profilesHaveH3Jet {L : ℝ} (hL : 0 < L) (f : S) :
    HasComplexH3WeakJet L f.val (D f).val (D (D f)).val (D (D (D f))).val := by
  have derivOK (u : S) : HasIntervalComplexWeakDeriv L u.val (D u).val :=
    (complexWeakDeriv_iff_components (profileMemLp L u) (profileMemLp L (D u))).mpr
      ⟨weakComponent hL u Complex.reCLM,weakComponent hL u Complex.imCLM⟩
  exact ⟨profileMemLp L f,profileMemLp L (D f),profileMemLp L (D (D f)),
    profileMemLp L (D (D (D f))),derivOK f,derivOK (D f),derivOK (D (D f))⟩

/-- Resolvent injectivity forces a classical homogeneous matched-slope
Dirichlet profile to vanish up to and including both endpoints. -/
theorem trivialKernelOutsideSpectrum {L : ℝ} (hL : 0 < L) {k : ℂ}
    (hk : k ∉ operatorSpectrum L) (f : S) (hb : boundary L f)
    (hode : ∀ x ∈ Ioo 0 L, eval x (K f)+k*eval x f = 0) :
    ∀ x ∈ Icc 0 L, eval x f = 0 := by
  have hres : k ∈ resolvent L := by simpa only [operatorSpectrum, Set.mem_compl_iff, not_not] using hk
  obtain ⟨R,hR⟩ := hres
  let u : IntervalCL2 L := (profileMemLp L f).toLp
  have ha : ⇑u =ᵐ[intervalMeasure L] f.val := (profileMemLp L f).coeFn_toLp
  have hG : operatorGraph L u (k • u - 0) := by
    refine ⟨f.val,(D f).val,(D (D f)).val,(D (D (D f))).val,
      profilesHaveH3Jet hL f,ha,?_,(profileContinuous f).continuousOn,
      (profileContinuous (D f)).continuousOn,hb⟩
    rw [sub_zero]
    filter_upwards [Lp.coeFn_smul k u, ha, ae_restrict_mem (μ := volume) measurableSet_Ioo]
      with x hs hu hx
    have ho := hode x hx
    change (D f).val x + (D (D (D f))).val x + k*(f.val x) = 0 at ho
    rw [hs,Pi.smul_apply,smul_eq_mul,hu]
    linear_combination ho
  have hu : u = 0 := by simpa only [map_zero] using (hR u 0).mp hG
  rw [hu] at ha
  have hz : f.val =ᵐ[intervalMeasure L] (0 : ℝ → ℂ) :=
    ha.symm.trans (Lp.coeFn_zero ..)
  have hi := Measure.eqOn_Ioo_of_ae_eq volume hz (profileContinuous f).continuousOn continuousOn_const
  have hc : EqOn f.val (0 : ℝ → ℂ) (Icc 0 L) :=
    hi.of_subset_closure (profileContinuous f).continuousOn continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hL.ne])
  exact fun x hx => hc hx

theorem admissibleKernels {L a : ℝ} (hL : 0 < L) (ha : a ∈ admissibleParameters L) :
    ∀ k ∈ ({spectralParameter a,2*spectralParameter a} : Set ℂ), ∀ f : S, boundary L f →
      (∀ x ∈ Ioo 0 L, eval x (K f)+k*eval x f = 0) → ∀ x ∈ Icc 0 L, eval x f = 0 := by
  intro k hk
  rcases Set.mem_insert_iff.mp hk with h | h
  · exact h ▸ trivialKernelOutsideSpectrum hL ha.2.1
  · exact (Set.mem_singleton_iff.mp h) ▸ trivialKernelOutsideSpectrum hL ha.2.2

theorem admissibleParameter_ne_zero {L a : ℝ} (ha : a ∈ admissibleParameters L) :
    spectralParameter a ≠ 0 := by
  have hs : 0 < Real.sqrt 3 := by positivity
  have hs' : Real.sqrt 3 < 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have hh : 1/2 < 1/Real.sqrt 3 := (lt_div_iff₀ hs).mpr (by linarith)
  have hside : a < -1/2 ∨ 1/2 < a := by
    by_contra! h
    exact ha.1 ⟨by linarith [h.1],by linarith [h.2]⟩
  have h0 : a ≠ 0 := by rcases hside with h|h <;> linarith
  have hquad : 4*a^2-1 ≠ 0 := by
    rcases hside with h|h
    · nlinarith [mul_pos_of_neg_of_neg (show a-1/2 < 0 by linarith) (show a+1/2 < 0 by linarith)]
    · nlinarith [mul_pos (show 0 < a-1/2 by linarith) (show 0 < a+1/2 by linarith)]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (by exact_mod_cast h0)) (by exact_mod_cast hquad)

/-- The terminal difference vanishes for every CC04 admissible parameter
and every smooth tuple satisfying the original defining BVP data. -/
theorem endpointDifferenceOnSigma (n : ℕ) (hn : 0 < n) {L a : ℝ} (hlen : L = 2*Real.pi*n)
    (ha : a ∈ admissibleParameters L) (y z phi psi delta : S)
    (hy : ∀ x ∈ Ioo 0 L, eval x (K y) = -spectralParameter a * eval x y)
    (hz : ∀ x ∈ Ioo 0 L, eval x (K z) = -(2*spectralParameter a)*eval x z-eval x y*eval x (D y))
    (yz0 : eval 0 y = 0 ∧ eval 0 z = 0) (yzL : eval L y = 0 ∧ eval L z = 0)
    (hphi : ∀ x ∈ Ioo 0 L, eval x (K phi)+spectralParameter a*eval x phi = eval x y*(Real.sin x:ℂ))
    (hpsi : ∀ x ∈ Ioo 0 L, eval x (K psi)+(2*spectralParameter a)*eval x psi = eval x z*(Real.sin x:ℂ))
    (hdelta : ∀ x ∈ Ioo 0 L, eval x (K delta)+(2*spectralParameter a)*eval x delta =
      eval x y*eval x (D phi))
    (bphi : boundary L phi) (bpsi : boundary L psi) (bdelta : boundary L delta) :
    deriv delta.val L - deriv psi.val L = 0 := by
  have hL : 0 < L := hlen ▸ mul_pos (mul_pos (by norm_num) Real.pi_pos) (Nat.cast_pos.mpr hn)
  exact endpointDifferenceAtCriticalLength n hn (admissibleParameter_ne_zero ha)
    hlen y z phi psi delta hy hz yz0 yzL hphi hpsi hdelta bphi bpsi bdelta (admissibleKernels hL ha)

/-- The defining equations and boundary conditions (2.47)–(2.48), (2.53)–(2.54),
(2.56), (2.61)–(2.62), (2.64)–(2.65), (2.72)–(2.73) on the closed interval.
This allows every nonzero Dirichlet y, including the paper's choice (2.81). -/
structure BoundaryValueProfiles (L a : ℝ) where
  y : S
  z : S
  phi : S
  psi : S
  delta : S
  yODE : ∀ x ∈ Ioo 0 L, eval x (K y) = -spectralParameter a * eval x y
  y0 : eval 0 y = 0
  yL : eval L y = 0
  yNonzero : ∃ x ∈ Icc 0 L, eval x y ≠ 0
  zODE : ∀ x ∈ Ioo 0 L, eval x (K z) = -(2*spectralParameter a)*eval x z-eval x y*eval x (D y)
  zBoundary : boundary L z
  phiODE : ∀ x ∈ Ioo 0 L, eval x (K phi)+spectralParameter a*eval x phi = eval x y*(Real.sin x:ℂ)
  phiBoundary : boundary L phi
  psiODE : ∀ x ∈ Ioo 0 L, eval x (K psi)+(2*spectralParameter a)*eval x psi = eval x z*(Real.sin x:ℂ)
  psiBoundary : boundary L psi
  deltaODE : ∀ x ∈ Ioo 0 L, eval x (K delta)+(2*spectralParameter a)*eval x delta = eval x y*eval x (D phi)
  deltaBoundary : boundary L delta

def BoundaryValueProfiles.endpointDifference {L a : ℝ} (P : BoundaryValueProfiles L a) : ℂ :=
  deriv P.delta.val L - deriv P.psi.val L

theorem BoundaryValueProfiles.endpointDifference_eq_zero (n : ℕ) (hn : 0 < n) {L a : ℝ}
    (hlen : L = 2*Real.pi*n) (ha : a ∈ admissibleParameters L) (P : BoundaryValueProfiles L a) :
    P.endpointDifference = 0 :=
  endpointDifferenceOnSigma n hn hlen ha P.y P.z P.phi P.psi P.delta P.yODE P.zODE
    ⟨P.y0,P.zBoundary.1⟩ ⟨P.yL,P.zBoundary.2.1⟩ P.phiODE P.psiODE P.deltaODE
    P.phiBoundary P.psiBoundary P.deltaBoundary

/-- The negation of a nonzero endpoint witness, allowing even arbitrary nonzero
y satisfying the original homogeneous y problem. -/
theorem noNonzeroEndpointWitness (n : ℕ) (hn : 0 < n) {L : ℝ} (hlen : L = 2*Real.pi*n) :
    ¬ ∃ a ∈ admissibleParameters L, ∃ P : BoundaryValueProfiles L a, P.endpointDifference ≠ 0 := by
  rintro ⟨a,ha,P,hP⟩
  exact hP (P.endpointDifference_eq_zero n hn hlen ha)

/-- With any choice of the CC04 defining profiles at each parameter, the
resulting endpoint function on Σ is identically zero. -/
theorem endpointFunction_eq_zero (n : ℕ) (hn : 0 < n) {L : ℝ} (hlen : L = 2*Real.pi*n)
    (P : ∀ a : admissibleParameters L, BoundaryValueProfiles L a) :
    (fun a => (P a).endpointDifference) = 0 := by
  funext a
  exact (P a).endpointDifference_eq_zero n hn hlen a.property

end KdVFull.Literature.CC04
