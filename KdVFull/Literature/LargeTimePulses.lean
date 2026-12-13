module
public import KdVFull.Literature.LargeTimeFourierFrame
public import KdVFull.Literature.LargeTimeRangeFrame

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1400000
open KdV MeasureTheory Finset
namespace KdVFull.Literature.LargeTime

variable {U M : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  {κ ι : Type*} [Fintype κ] [Fintype ι]

theorem diagonal_pulse_sum (Q : U →L[ℝ] U →L[ℝ] M) (u : κ → U)
    (off : ∀ i j, i≠j → Q (u i) (u j)=0) (c d : κ → ℝ) :
    Q (∑ i, c i • u i) (∑ i, d i • u i) = ∑ i, (c i*d i) • Q (u i) (u i) := by
  classical
  simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (c i) (d i)]
  apply Finset.sum_eq_single i
  · intro j _ ne
    simp [off j i ne]
  · simp

variable {L T : ℝ}

/-- Disjoint linear state pulses have exactly zero mixed Duhamel response,
even if their boundary controls are merely in L². -/
theorem disjoint_duhamel (hL : 0<L) (hT : 0<T) (F : LinearNeumannResponse hL.le hT.le)
    (y z : EnergyBanach hL.le hT.le)
    (sep : ∀ᵐ t ∂intervalMeasure T, energyCurve y t=0 ∨ energyCurve z t=0) :
    F.duhamel y z=0 := by
  have g0 {a : EnergyBanach hL.le hT.le} :
      ∀ᵐ t ∂intervalMeasure T, energyCurve a t=0 → a.val.2 t=0 := by
    filter_upwards [(energyPair_iff hL.le hT.le a.val).mp a.property] with t ht
    intro e
    change DirichletSlice L (energyCurve a t) _ at ht
    rw [e] at ht
    exact ht.gradient_unique hL ((dirichletSlice_iff hL.le 0 0).mpr (by simp))
  have p : energyProductCLM hL.le hT.le y z=0 := by
    apply Lp.ext
    filter_upwards [(spatialProductCLM hL.le).coeFn_holder (r:=1) y.val.2 z.val.2,
      sep,g0 (a:=y),g0 (a:=z),Lp.coeFn_zero (IntervalL2 L) 1 (intervalMeasure T)] with t et s hy hz e0
    change energyProductCLM hL.le hT.le y z t=spatialProductCLM hL.le (y.val.2 t) (z.val.2 t) at et
    rw [et,e0]
    rcases s with h|h
    · simp [hy h]
    · simp [hz h]
  rw [F.duhamel_apply,p,neg_zero,map_zero]

/-- Assemble a genuine control frame using disjoint returning linear pulses
and their sampled single-pulse second-order terminal vectors. -/
theorem frame_of_sampled_pulses (hL : 0<L) (hT : 0<T)
    (f : ι → ℕ) (hf : ∀ i, 0<f i) (hi : Function.Injective f)
    (W : IntervalL2 L →L[ℝ] (ι → ℂ))
    (kernel : W.ker=((terminalEnergy hL hT).comp (boundaryResponse hL hT)).range)
    (V : ι → ι → ℂ) (hv : ∀ i, V i i≠0) (u : ι × Fin (samples f) → IntervalL2 T)
    (ret : ∀ p, terminalEnergy hL hT (boundaryResponse hL hT (u p))=0)
    (sep : ∀ p q, p≠q → ∀ᵐ t ∂intervalMeasure T,
      energyCurve (boundaryResponse hL hT (u p)) t=0 ∨ energyCurve (boundaryResponse hL hT (u q)) t=0)
    (diagonal : ∀ p j, let C := boundaryResponse hL hT
      let B := (Spectrum.observationResponse hL hT).duhamel
      W (terminalEnergy hL hT (B (C (u p)) (C (u p)))) j =
      wave (phaseStep (samples f)) (f j) p.2.val*V p.1 j) :
    Nonempty (SecondOrderControlFrame hL hT) := by
  classical
  let K := ι × Fin (samples f)
  let F := Spectrum.observationResponse hL hT
  let E := terminalEnergy hL hT
  let B := F.duhamel
  let C := boundaryResponse hL hT
  let Q := (((W.comp E).postcomp _).comp B).bilinearComp C C
  let c := fun p : K => (variation f V p.1 p.2.val).comp W
  let P := ∑ p : K, (c p).smulRight (u p)
  let a := ∑ p : K, u p
  have Pv (x) : P x=∑ p : K, c p x • u p := by simp [P,_root_.sum_apply]
  have off (p q : K) (n : p≠q) : Q (u p) (u q)=0 := by
    change W (E (F.duhamel (C (u p)) (C (u q))))=0
    rw [disjoint_duhamel hL hT F _ _ (sep p q n),map_zero,map_zero]
  have dg (p : K) (j : ι) : Q (u p) (u p) j=wave (phaseStep (samples f)) (f j) p.2.val*V p.1 j :=
    diagonal p j
  have project (g d : K → ℝ) (j : ι) :
      Q (∑ p, g p • u p) (∑ p, d p • u p) j =
      ∑ p, ((g p*d p:ℝ):ℂ)*(wave (phaseStep (samples f)) (f j) p.2.val*V p.1 j) := by
    rw [diagonal_pulse_sum Q u off g d,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro p _
    change ((g p*d p:ℝ):ℂ)*Q (u p) (u p) j=_
    rw [dg]
  apply frame_of_modal_variations hL hT W a P kernel
  · simp only [a,map_sum,ret,Finset.sum_const_zero]
  · intro x
    rw [Pv]
    simp only [map_sum,map_smul,ret,smul_zero,Finset.sum_const_zero]
  · change Q a a=0
    ext j
    have h := project (fun _ => 1) (fun _ => 1) j
    change Q a a j=0
    calc
      _ = ∑ p : ι × Fin (samples f), wave (phaseStep (samples f)) (f j) p.2.val*V p.1 j := by
        simpa only [one_smul,one_mul,Complex.ofReal_one] using h
      _ = ∑ i, ∑ t : Fin (samples f), wave (phaseStep (samples f)) (f j) t.val*V i j :=
        Fintype.sum_prod_type _
      _ = ∑ i, ∑ t ∈ range (samples f), wave (phaseStep (samples f)) (f j) t*V i j :=
        Finset.sum_congr rfl (fun i _ => Fin.sum_univ_eq_sum_range
          (fun t => wave (phaseStep (samples f)) (f j) t*V i j) _)
      _ = 0 := reference_returns f hf V j
  · intro x
    change W (E (B (C a) (C (P x))+B (C (P x)) (C a)))=W x
    rw [map_add,map_add]
    change Q a (P x)+Q (P x) a=W x
    ext j
    have h₁ := project (fun _ => 1) (fun p => c p x) j
    have h₂ := project (fun p => c p x) (fun _ => 1) j
    simp only [one_mul,mul_one,one_smul,← Pv] at h₁ h₂
    change Q a (P x) j+Q (P x) a j=W x j
    rw [h₁,h₂,←Finset.sum_add_distrib,Fintype.sum_prod_type]
    have eq (i : ι) (t : Fin (samples f)) :
        (c (i,t) x:ℂ)*(wave (phaseStep (samples f)) (f j) t.val*V i j)+
        (c (i,t) x:ℂ)*(wave (phaseStep (samples f)) (f j) t.val*V i j) =
        ((2*(variation f V i t.val (W x):ℂ))*wave (phaseStep (samples f)) (f j) t.val)*V i j := by
      change (variation f V i t.val (W x):ℂ)*_+(variation f V i t.val (W x):ℂ)*_=_
      ring
    simp only [eq]
    apply Eq.trans _ (linearized_rotation_right_inverse f hf hi V hv (W x) j)
    exact Finset.sum_congr rfl (fun i _ => Fin.sum_univ_eq_sum_range
      (fun t => ((2*(variation f V i t (W x):ℂ))*wave (phaseStep (samples f)) (f j) t)*V i j) _)

end KdVFull.Literature.LargeTime
