module
public import KdVFull.Literature.LargeTimePulses
public import KdVFull.Literature.LargeTimeSchedule
public import KdVFull.Spectrum.ReturnClassicalJet

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1800000
open Set KdV KdV.Spectrum KdVFull.Spectrum MeasureTheory
namespace KdVFull.Literature.LargeTime

variable {k l : ℕ}

/-- A finite time schedule produces a second-order right inverse for the
actual boundary-control map at every sufficiently long duration. -/
theorem large_time_frames_of_jets (hk : 0<k) (ns : ¬ Paper.IsStaticLength (length k l))
    (jets : ∀ S > (0:ℝ), Nonempty (CompactAiryJet (length k l) S)) :
    ∃ U > (0:ℝ), ∀ T, U<T → ∃ hT : 0<T, Nonempty (SecondOrderControlFrame (length_pos (l:=l) hk) hT) := by
  classical
  let L := length k l
  let hL : 0<L := length_pos hk
  let I := StrictPair (form k l)
  let f : I → ℕ := modeIndex
  let N := samples f
  let K := I × Fin N
  let τ := tick (form k l) N
  have hτ : 0<τ := tick_positive hk
  obtain ⟨S,hS,step,cost,cap⟩ := seed_window (l:=l) hk
  obtain ⟨J⟩ := jets S hS
  let a := fun p : K => τ*(slot f p:ℝ)
  have ap (p : K) : 0≤a p := mul_nonneg hτ.le (Nat.cast_nonneg _)
  let U := (∑ p : K, a p)+S
  have Upos : 0<U := add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun p _ => ap p)) hS
  have cover (p : K) : a p+S≤U := add_le_add (Finset.single_le_sum (fun q _ => ap q) (Finset.mem_univ p)) le_rfl
  have gap (p q : K) (le : slot f p<slot f q) : a p+S≤a q := by
    have nle : (slot f p:ℝ)+1≤(slot f q:ℝ) := by exact_mod_cast le
    have t := mul_le_mul_of_nonneg_left nle hτ.le
    change τ*(slot f p:ℝ)+S≤τ*(slot f q:ℝ)
    change S≤τ at step
    linarith only [t,step]
  refine ⟨U,Upos,?_⟩
  intro T hT'
  let hT := Upos.trans hT'
  let W := missingCoordinates (l:=l) hk
  let Z := J.pulseResponse hL hS 0
  let V := fun (_ : I) (j : I) => Complex.exp ((((strictData j).p*(S-T):ℝ):ℂ)*Complex.I)*W Z j
  let u := fun p : K => J.pulseControl T (a p)
  have endT (p : K) : a p+S≤T := (cover p).trans hT'.le
  refine ⟨hT,frame_of_sampled_pulses hL hT f modeIndex_pos (modeIndex_injective _) W
    (missingCoordinates_ker hk ns hT) V (fun i => mul_ne_zero (Complex.exp_ne_zero _)
      (J.pulse_coordinate_nonzero hk hS i (cap i) cost)) u
    (fun p => J.pulse_returns hL hT (ap p) (endT p)) ?_ ?_⟩
  · intro p q ne
    have e := (slot_injective f).ne ne
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    have tr : t∈Icc 0 T := Ioo_subset_Icc_self ht
    rcases lt_or_gt_of_ne e with lt|gt
    · rcases le_or_gt t (a q) with z|z
      · exact Or.inr (J.pulse_curve_zero hL hT (ap q) tr (Or.inl z))
      · exact Or.inl (J.pulse_curve_zero hL hT (ap p) tr (Or.inr ((gap p q lt).trans z.le)))
    · rcases le_or_gt t (a p) with z|z
      · exact Or.inl (J.pulse_curve_zero hL hT (ap p) tr (Or.inl z))
      · exact Or.inr (J.pulse_curve_zero hL hT (ap q) tr (Or.inr ((gap q p gt).trans z.le)))
  · intro p j
    let G := strictData j
    change W (terminalEnergy hL hT ((Spectrum.observationResponse hL hT).duhamel
      (boundaryResponse hL hT (J.pulseControl T (a p))) (boundaryResponse hL hT (J.pulseControl T (a p))))) j=_
    rw [←J.pulseResponse_eq hL hT (a p)]
    have translated := J.pulse_coordinate hk hS hT j (ap p) (endT p)
    have two : Complex.exp (((G.p*(a p+S-T):ℝ):ℂ)*Complex.I) =
        Complex.exp (((G.p*(a p):ℝ):ℂ)*Complex.I)*Complex.exp (((G.p*(S-T):ℝ):ℂ)*Complex.I) := by
      rw [←Complex.exp_add]
      congr 1
      push_cast
      ring
    have eq : Complex.exp (((G.p*(a p):ℝ):ℂ)*Complex.I)=wave (phaseStep N) (f j) p.2.val := slot_phase p j
    calc
      _ = Complex.exp (((G.p*(a p+S-T):ℝ):ℂ)*Complex.I)*W Z j := translated
      _ = _ := by rw [two,eq,mul_assoc]

/-- Every nonstatic critical length has an actual control frame at all
durations beyond a common threshold. -/
theorem large_time_frames (hk : 0<k) (ns : ¬ Paper.IsStaticLength (length k l)) :
    ∃ U > (0:ℝ), ∀ T, U<T → ∃ hT : 0<T, Nonempty (SecondOrderControlFrame (length_pos (l:=l) hk) hT) :=
  large_time_frames_of_jets hk ns (fun _ hS => compactAiryJet_exists (length_pos hk) hS)

/-- The large-time positive assertion in the physical Nguyen solution
relation at every nonstatic critical length. -/
theorem nonstatic_large_time_exact (L : ℝ) (_hL : 0<L) (crit : Paper.IsCritical L)
    (ns : ¬ Paper.IsStaticLength L) :
    ∃ U > (0:ℝ), ∀ T, U<T → Endpoints.exactSumBall (Endpoints.nguyenReach L T) := by
  obtain ⟨k,l,hk,_,rfl⟩ := crit
  obtain ⟨U,hU,frame⟩ := large_time_frames hk ns
  refine ⟨U,hU,?_⟩
  intro T ht
  obtain ⟨hT,⟨F⟩⟩ := frame T ht
  exact exact_of_second_order_frame (length_pos hk) hT F

end KdVFull.Literature.LargeTime
