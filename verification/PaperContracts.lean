module
public import KdVFull

/-! Type checks against the manuscript-facing statements. This file is outside
the proof library and imports only its public entry point. -/
noncomputable section
open Set KdV KdV.Estimates MeasureTheory
namespace KdVFull.ManuscriptContracts

private theorem smooth_state_nonzero {L : ℝ} (ψ : SmoothInput L) (hn : ψ ≠ 0) : testState ψ ≠ 0 := by
  intro hz
  have ae := (smooth_memLp ψ).coeFn_toLp.symm
  change ⇑ψ =ᵐ[intervalMeasure L] ⇑(testState ψ) at ae
  rw [hz] at ae
  have inside := Measure.eqOn_Ioo_of_ae_eq volume (ae.trans (Lp.coeFn_zero ..))
    ψ.contDiff.continuous.continuousOn continuousOn_const
  apply hn
  apply TestFunction.ext
  intro x
  change ψ x = 0
  by_cases hx : x ∈ Ioo 0 L
  · exact inside hx
  · exact image_eq_zero_of_notMem_tsupport (fun ht => hx (ψ.tsupport_subset ht))

-- Theorem 1.1. The quantitative bound uses the actual time maximum.
example (n : ℕ) (hn : 0 < n) :
    let L : ℝ := 2*Real.pi*n
    ∃ C > (0 : ℝ), ∀ ψ : SmoothInput L, ψ ≠ 0 → (∀ x, 0 ≤ ψ x) →
    ∃ c > (0 : ℝ), ∀ ρ > (0 : ℝ), ∀ T > (0 : ℝ), ∀ y : ℝ → IntervalL2 L,
      Static.DistributionKdV L T y →
      (y 0 = ρ • testState ψ → y T ≠ 0) ∧ (y 0 = 0 → y T ≠ ρ • testState ψ) ∧
      (∀ M, IsGreatest ((fun t => ‖y t‖) '' Icc 0 T) M → M ≤ 1 →
        y 0 = ρ • testState ψ → c*ρ*Real.exp (-C*M*T) ≤ ‖y T‖) := by
  obtain ⟨C,hC,main⟩ := Paper.static_obstruction n hn
  exact ⟨C,hC,fun ψ hψ => main ψ (smooth_state_nonzero ψ hψ)⟩

-- Theorem 1.2. The fixed ray and constants precede the three small inputs.
example {L S : ℝ} (hL : 0<L) (hS : 0<S) (hc : Paper.IsCritical L)
    (hd : 2 ≤ Module.rank ℝ (Spectrum.unreachable hL.le hS.le)) :
    ∃ T₀ η r c : ℝ, 0<T₀ ∧ 0<η ∧ 0<r ∧ 0<c ∧ ∃ ψ : SmoothInput L,
      testState ψ≠0 ∧ ∀ T, 0<T → T≤T₀ → ∀ ρ, 0<ρ → ρ<r →
      ∀ u : IntervalL2 T, ‖u‖<η →
        (∃ y, NguyenSolution (ρ • testState ψ,u) y) ∧
        ∀ y, NguyenSolution (ρ • testState ψ,u) y → c*ρ≤‖y T‖ :=
  Paper.rotating_obstruction L hL hc S hS hd

-- Corollary 1.3. Both equivalences and the distinct short/long thresholds.
example (L : ℝ) (hL : 0<L) :
    ((∀ T > (0:ℝ), LocallyNull (Endpoints.nguyenReach L T)) ↔ ¬ Paper.IsCritical L) ∧
    ((∀ T > (0:ℝ), Endpoints.exactSumBall (Endpoints.nguyenReach L T)) ↔ ¬ Paper.IsCritical L) ∧
    (Paper.IsStaticLength L → ∀ T > (0:ℝ),
      ¬ Endpoints.unrestrictedNull (Endpoints.nguyenReach L T) ∧
      ¬ Endpoints.unrestrictedFromZero (Endpoints.nguyenReach L T)) ∧
    (Paper.IsCritical L → ¬ Paper.IsStaticLength L → ∃ S U : ℝ, 0<S ∧ 0<U ∧
      (∀ T > (0:ℝ), T≤S → ¬ LocallyNull (Endpoints.nguyenReach L T)) ∧
      ∀ T, U<T → Endpoints.exactSumBall (Endpoints.nguyenReach L T)) :=
  Paper.classification L hL

-- Corollary 1.3(iii). Large-time square-root control bound at non-static critical lengths.
example {L : ℝ} (hc : Paper.IsCritical L) (ns : ¬ Paper.IsStaticLength L) :
    ∃ U > (0:ℝ), ∀ T, U<T → ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ x z : IntervalL2 L,
      ‖x‖+‖z‖<δ → ∃ u : IntervalL2 T, ‖u‖≤C*Real.sqrt (‖x‖+‖z‖) ∧
        Endpoints.nguyenReach L T x u z :=
  Paper.large_time_sqrt_estimate hc ns

-- Corollary 1.4. All nonnegative exponents and the unrestricted static case.
example {L : ℝ} (hL : 0<L) (hc : Paper.IsCritical L) :
    (∃ S > (0:ℝ), ∀ T > (0:ℝ), T≤S →
      (∀ s : ℝ, ∀ hs : 0≤s, ¬ Paper.powerNull hL T hs ∧ ¬ Paper.powerExact hL T hs) ∧
      IsLeast {s : ℝ | ∃ hs : 0≤s, ¬ Paper.powerNull hL T hs} 0) ∧
    (Paper.IsStaticLength L → ∀ T > (0:ℝ), ∀ s : ℝ, ∀ hs : 0≤s,
      ¬ Endpoints.unrestrictedNull (Paper.powerReach hL T hs) ∧
      ¬ Endpoints.unrestrictedFromZero (Paper.powerReach hL T hs)) :=
  Paper.endpoint_powers L hL hc

example {L s : ℝ} (hL : 0<L) (hs : 0≤s) (x y : IntervalL2 L) :
    (x,y) ∈ Endpoints.realPowerGraph hL hs ↔
      (embedReal L x,embedReal L y) ∈ Endpoints.sectorialPowerGraph hL s :=
  Endpoints.real_sectorial_graph hL hs x y

/- The real domain is also the intersection of the complex domain with the
real state space, even if one initially allows any complex output. -/
open Endpoints in
private theorem real_input_domain {L s : ℝ} (hL : 0<L) (hs : 0≤s) (x : IntervalL2 L)
    (z : IntervalCL2 L) (hz : (embedReal L x,z) ∈ sectorialPowerGraph hL s) :
    (x,rePart L z) ∈ realPowerGraph hL hs ∧ embedReal L (rePart L z)=z := by
  let P := (embedReal L).comp (rePart L)
  let R := complexPositiveResolvent hL
  let S := 1-R 1
  have pR (t : ℝ) (v : IntervalCL2 L) : P (R t v)=R t (P v) := by
    apply complex_ext <;> simp [P,R,complexPositiveResolvent,(complexify_parts ..).1,(complexify_parts ..).2]
  have pS (v : IntervalCL2 L) : P (S v)=S (P v) := by
    change P (v-R 1 v)=P v-R 1 (P v)
    rw [map_sub,pR]
  have power (A : IntervalCL2 L →L[ℂ] IntervalCL2 L) (c : ∀ v, P (A v)= A (P v))
      (m : ℕ) (v : IntervalCL2 L) : P ((A^m) v)=(A^m) (P v) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,c,ih]
  have fraction {α : ℝ} (ha : α∈Ioo 0 1) (v : IntervalCL2 L) :
      P (regularizedFraction hL α v)=regularizedFraction hL α (P v) := by
    have j := regularized_kernel_integrable hL ha
    have hv : IntegrableOn (fun t => regularizedKernel hL α t v) (Ioi 0) :=
      (ContinuousLinearMap.apply ℂ (IntervalCL2 L) v).integrable_comp j
    change P ((Real.sin (Real.pi*α)/Real.pi) • (∫ t in Ioi 0, regularizedKernel hL α t) v)=
      (Real.sin (Real.pi*α)/Real.pi) • (∫ t in Ioi 0, regularizedKernel hL α t) (P v)
    rw [map_smul,ContinuousLinearMap.integral_apply j,ContinuousLinearMap.integral_apply j,←P.integral_comp_comm hv]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    change P (t^(α-1) • R t (S v))=t^(α-1) • R t (S (P v))
    rw [map_smul,pR,pS]
  rw [sectorial_equals_balakrishnan hL hs] at hz
  have px : P (embedReal L x)=embedReal L x := by simp [P]
  have projected : (embedReal L x,P z)∈closure (positivePowerCore hL s) := by
    rw [regularized_equals_closed_power hL hs] at hz ⊢
    let m := ⌊s⌋₊
    by_cases e : s=(⌊s⌋₊:ℝ)
    · simp only [regularizedPositiveGraph,ite_eq_left e,mem_ofPred_eq] at hz ⊢
      change ((R 1)^m) (P z)=(S^m) (embedReal L x)
      rw [←power _ (pR 1)]
      exact (congrArg P hz).trans ((power S pS m _).trans (congrArg (S^m) px))
    · have ha : s-(m:ℝ)∈Ioo 0 1 := ⟨sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le hs) (Ne.symm e)),
          by dsimp [m]; linarith [Nat.lt_floor_add_one s]⟩
      simp only [regularizedPositiveGraph,ite_eq_right e,mem_ofPred_eq] at hz ⊢
      change ((R 1)^(m+1)) (P z)=regularizedFraction hL (s-m) ((S^m) (embedReal L x))
      rw [←power _ (pR 1)]
      exact (congrArg P hz).trans ((fraction ha _).trans
        (congrArg (regularizedFraction hL (s-m)) ((power S pS m _).trans (congrArg (S^m) px))))
  exact ⟨projected,positive_power_single_valued hL hs projected hz⟩

public theorem real_sectorial_domain {L s : ℝ} (hL : 0<L) (hs : 0≤s) (x : IntervalL2 L) :
    (∃ z : IntervalCL2 L, (embedReal L x,z)∈Endpoints.sectorialPowerGraph hL s) ↔
      ∃ y : IntervalL2 L, (x,y)∈Endpoints.realPowerGraph hL hs := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨rePart L z,(real_input_domain hL hs x z hz).1⟩
  · rintro ⟨y,hy⟩
    exact ⟨embedReal L y,(Endpoints.real_sectorial_graph hL hs x y).mp hy⟩

-- Proposition 2.1. Both dimensions are attached to the physical reachable set.
example (k l : ℕ) (hk : 0<k) (hl : 0<l) (T : ℝ) (hT : 0<T) :
    let Q := KdV.Spectrum.form k l
    let M := Spectrum.unreachable (KdV.Spectrum.length_pos (l:=l) hk).le hT.le
    FiniteDimensional ℝ M ∧ Module.finrank ℝ M=(Arithmetic.reps Q).card ∧
      (Module.finrank ℝ M : ℤ)=(∑ d ∈ Q.divisors, Arithmetic.chi3 d)-Arithmetic.squareTerm Q :=
  Paper.dimension_formula k l hk hl T hT

-- Lemma 3.1. The two integrals include the actual inhomogeneous flux.
example {L T : ℝ} (hL : 0<L) (hT : 0<T) (j : ℕ)
    {a : ℝ → IntervalL2 L} {G : ℝ → Static.SpatialL1 L}
    (he : Static.EnergyTrajectory L T a) (hp : Static.DistributionLaw L T 3 a G)
    (hg : ContinuousOn G (Icc 0 T)) :
    ContDiffOn ℝ 1 (fun t => Static.orderedValue hL (a t) j) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∀ P : Static.DirichletEigenProfile (a t) (Static.orderedState hL (a t) j)
          (Static.orderedValue hL (a t) j),
        HasDerivWithinAt (fun u => Static.orderedValue hL (a u) j)
          ((4*Static.orderedValue hL (a t) j-1)*(∫ x, a t x*deriv (fun z => P.value z^2) x ∂intervalMeasure L)
          + ∫ x, G t x*deriv (fun z => P.value z^2) x ∂intervalMeasure L) (Icc 0 T) t :=
  Paper.dirichlet_balance hL hT j he hp hg

-- Section 3.2. Vanishing of the cubic power-series coefficient.
example (n : ℕ) (hn : 0<n) {L T : ℝ} (len : L=2*Real.pi*n) (hT : 0<T)
    {α β : ℝ → IntervalL2 L} (eα : Static.EnergyTrajectory L T α)
    (eβ : Static.EnergyTrajectory L T β)
    (kα : Static.DistributionLaw L T 0 α 0)
    (kβ : Static.DistributionLaw L T 0 β (fun t => -(1/2:ℝ) • Static.squareL1 (α t)))
    (a0 : α 0 = 0) (at' : α T = 0) (b0 : β 0 = 0) (bt : β T = 0) :
    (∫ t, ∫ x, α t x*β t x*Real.sin x ∂intervalMeasure L ∂intervalMeasure T) = 0 :=
  Static.cubic_coefficient_zero n hn len hT eα eβ kα kβ a0 at' b0 bt

-- Section 3.2. Wronskian check that δ_λ'(L) - ψ_λ'(L) = 0 in Coron–Crépeau Lemma 11.
example (n : ℕ) (hn : 0<n) {a : ℝ}
    (ha : a ∈ Literature.CC04.admissibleParameters (2*Real.pi*n)) :
    ∃ P : Literature.CC04.BoundaryValueProfiles (2*Real.pi*n) a,
      P.y = Literature.CC04.printedWave (2*Real.pi*n) a ∧ P.endpointDifference = 0 :=
  Literature.explicit_cc04_profiles n hn ha

-- Remark 3.2. Unconjugated -e^{2 i b₀ x} in Appendix (C.6) leaves a nonzero ODE residual.
example {L a b : ℝ} (ha : a ∈ Literature.CC04.admissibleParameters L)
    (q : (Literature.CC04.rootWidth b)^2 = 3*b^2 - 1)
    (par : Literature.CC04.spectralParameter b = -2 * Literature.CC04.spectralParameter a)
    (M : ℂ) (x : ℝ) :
    Static.CubicProfiles.eval x (Static.CubicProfiles.K (Literature.CC04.appendixZ L a b M)) +
      2 * Literature.CC04.spectralParameter a *
        Static.CubicProfiles.eval x (Literature.CC04.appendixZ L a b M) +
      Static.CubicProfiles.eval x (Literature.CC04.printedWave L a) *
        Static.CubicProfiles.eval x
          (Static.CubicProfiles.D (Literature.CC04.printedWave L a)) =
      2 * M * Literature.CC04.spectralParameter b *
        Static.CubicProfiles.eval x
          (Literature.CC04.wave (Literature.CC04.lastRate b)) :=
  Literature.CC04.appendixZ_residual ha q par M x

-- Remark 3.2. The printed Appendix (C.3) formula fails the inhomogeneous Dirichlet BVP for every M.
example {L a b : ℝ} (hL : 0<L) (ha : a ∈ Literature.CC04.admissibleParameters L)
    (hb : 0 < Literature.CC04.rootWidth b)
    (par : Literature.CC04.spectralParameter b = -2 * Literature.CC04.spectralParameter a)
    (M : ℂ) :
    ¬ ((∀ x ∈ Ioo 0 L,
          Static.CubicProfiles.eval x
            (Static.CubicProfiles.K (Literature.CC04.appendixZ L a b M)) +
            2 * Literature.CC04.spectralParameter a *
              Static.CubicProfiles.eval x (Literature.CC04.appendixZ L a b M) =
            -Static.CubicProfiles.eval x (Literature.CC04.printedWave L a) *
              Static.CubicProfiles.eval x
                (Static.CubicProfiles.D (Literature.CC04.printedWave L a))) ∧
        Static.CubicProfiles.eval L (Literature.CC04.appendixZ L a b M) = 0) :=
  Literature.CC04.appendix_C3_fails_BVP hL ha hb par M

private theorem spatialL2_eq_on {L : ℝ} (hL : 0 ≤ L) {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Icc 0 L, f x = g x) : spatialL2 L f = spatialL2 L g := by
  apply congrArg Real.sqrt
  exact intervalIntegral.integral_congr fun x hx =>
    congrArg (fun z : ℝ => z^2) (hfg x (uIcc_of_le hL ▸ hx))

-- Lemma 4.1 (part 1). Unrestricted existence and uniqueness on the closed cylinder.
example {L T : ℝ} (hL : 0<L) (hT : 0<T) (Y : KdV.Lift.CylinderSource L T) :
    ∃! p : Icc (0:ℝ) T → Icc (0:ℝ) L → ℝ × ℝ,
      ∃ F : Moment.ClassicalField L, Lift.SolvesPair Y F ∧ F.val T 0 = 1 ∧ F.dx T 0 = 0 ∧
        ∀ t x, p t x = (F.val t x, F.dx t x) :=
  Lift.existsUnique_physical_profile hL hT Y

-- Lemma 4.1 (part 2). Measure the data by the physical trace; for sufficiently small ε,
-- the unique classical solution satisfies f > 1/2 and both H² estimates.
example {L : ℝ} (hL : 0<L) :
    ∃ δ C D : ℝ, 0<δ ∧ 0<C ∧ 0<D ∧ ∀ {T : ℝ}, 0<T → T≤1 →
      ∀ Y : KdV.Lift.CylinderSource L T, (∀ t ∈ Icc 0 T, Y.y t L=0) →
      ∀ ε : ℝ, ε=spatialL2 L (Y.y 0)+spatialL2 T (fun t => Y.y₁ t L) → ε≤δ →
      ∀ F : Moment.ClassicalField L, Lift.SolvesPair Y F →
        F.val T 0=1 → F.dx T 0=0 →
        (∀ t ∈ Icc 0 T, (∀ x ∈ Icc 0 L, 1/2<F.val t x) ∧
          Lift.spatialH2 L (fun x => F.val t x-1) (F.dx t) (F.dxx t)≤C*ε) ∧
        Lift.spatialH2 L (fun x => F.val T x-1) (F.dx T) (F.dxx T)≤D*spatialL2 L (Y.y T) := by
  obtain ⟨δ,C,D,hδ,hC,hD,hmain⟩ := Lift.backward_lift_from_data hL
  refine ⟨δ,C,D,hδ,hC,hD,fun {T} hT hT1 Y hR ε hε hle F hF hFT hFxT => ?_⟩
  obtain ⟨F₀,hF₀,hF₀T,hF₀xT,hB,hTerm⟩ := hmain hT hT1 Y hR ε hε hle
  have huniq := Lift.classical_pair_unique hL hT Y hF hF₀
    (hFT.trans hF₀T.symm) (hFxT.trans hF₀xT.symm)
  have hH2 (t : ℝ) (ht : t ∈ Icc 0 T) :
      Lift.spatialH2 L (fun x => F.val t x-1) (F.dx t) (F.dxx t) =
        Lift.spatialH2 L (fun x => F₀.val t x-1) (F₀.dx t) (F₀.dxx t) := by
    have h0 := spatialL2_eq_on hL.le (f := fun x => F.val t x-1) (g := fun x => F₀.val t x-1)
      (fun x hx => by rw [(huniq t ht x hx).1])
    have h1 := spatialL2_eq_on hL.le (f := F.dx t) (g := F₀.dx t)
      (fun x hx => (huniq t ht x hx).2)
    have h2 := spatialL2_eq_on hL.le (f := F.dxx t) (g := F₀.dxx t)
      (fun x hx => by rw [(hF t ht x hx).1,(hF₀ t ht x hx).1,(huniq t ht x hx).1])
    unfold Lift.spatialH2
    rw [h0,h1,h2]
  refine ⟨fun t ht => ⟨fun x hx => ?_,?_⟩,?_⟩
  · rw [(huniq t ht x hx).1]
    exact (hB t ht).1 x hx
  · rw [hH2 t ht]
    exact (hB t ht).2
  · rw [hH2 T ⟨hT.le,le_rfl⟩]
    exact hTerm

end KdVFull.ManuscriptContracts
