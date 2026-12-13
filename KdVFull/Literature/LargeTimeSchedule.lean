module
public import KdVFull.Literature.LargeTimePulseCoordinates

@[expose] public section
noncomputable section
open KdV KdV.Spectrum KdVFull.Spectrum Real Finset
namespace KdVFull.Literature.LargeTime

variable {ι : Type*} [Fintype ι]

def slot (f : ι → ℕ) (p : ι × Fin (samples f)) : ℕ :=
  p.2.val+samples f*(Fintype.equivFin ι p.1).val

theorem slot_injective (f : ι → ℕ) : Function.Injective (slot f) := by
  rintro ⟨i,n⟩ ⟨j,m⟩ e
  let N := samples f
  change n.val+N*(Fintype.equivFin ι i).val=m.val+N*(Fintype.equivFin ι j).val at e
  have hN : 0<N := by simp [N,samples]
  have hm := congrArg (· % N) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show n.val<N from n.isLt),
    Nat.mod_eq_of_lt (show m.val<N from m.isLt)] at hm
  have nm : n=m := Fin.ext hm
  subst m
  have hj := Nat.eq_of_mul_eq_mul_left hN (Nat.add_left_cancel e)
  have ij := (Fintype.equivFin ι).injective (Fin.ext hj)
  subst j
  rfl

variable {k l : ℕ}

theorem tick_positive (hk : 0<k) :
    0<tick (form k l) (samples (@modeIndex (form k l))) := by
  have q : 0<form k l := by unfold form; positivity
  have s : 0<samples (@modeIndex (form k l)) := by simp [samples]
  unfold tick clockScale
  positivity

theorem slot_phase (p : StrictPair (form k l) × Fin (samples (@modeIndex (form k l))))
    (i : StrictPair (form k l)) :
    Complex.exp ((((strictData i).p*(tick (form k l) (samples (@modeIndex (form k l)))*
      slot modeIndex p):ℝ):ℂ)*Complex.I) =
      wave (phaseStep (samples (@modeIndex (form k l)))) (modeIndex i) p.2.val := by
  let Q := form k l
  let N := samples (@modeIndex Q)
  let n := slot modeIndex p
  have eq : ((strictData i).p:ℂ)*(clockScale Q:ℂ)=(modeIndex i:ℂ) := by
    exact_mod_cast strictData_clock i
  calc
    _ = wave (phaseStep N) (modeIndex i) n := by
      unfold wave phaseStep tick
      rw [←Complex.exp_nat_mul,←Complex.exp_nat_mul,←eq]
      push_cast
      dsimp only [N,n,Q]
      ring_nf
    _ = _ := wave_period (by simp [N,samples]) _ _ _

/-- Choose a common coercive window for all represented frequencies, also
shorter than the spacing between different clock samples. -/
theorem seed_window (hk : 0<k) :
    ∃ S > (0:ℝ), S≤tick (form k l) (samples (@modeIndex (form k l))) ∧
      linearMomentCost (length k l)*(2*S)≤1/4 ∧
      ∀ i : StrictPair (form k l), 2*(strictData i).p*S≤π/6 := by
  let p : StrictPair (form k l) → ℝ := fun i => (strictData i).p
  let P := ∑ i, p i
  have pn (i) : 0≤p i := (strictData_pos i).le
  have Pn : 0≤P := Finset.sum_nonneg (fun i _ => pn i)
  let C := linearMomentCost (length k l)
  have Cn : 0≤C := by dsimp [C,linearMomentCost]; have := length_pos (l:=l) hk; positivity
  let τ := tick (form k l) (samples (@modeIndex (form k l)))
  let S := min τ (min (1/(8*(C+1))) ((π/6)/(2*(P+1))))
  have ss : 0<S := lt_min (tick_positive hk) (lt_min (by positivity) (by positivity))
  have sC : S≤1/(8*(C+1)) := (min_le_right ..).trans (min_le_left ..)
  have sP : S≤(π/6)/(2*(P+1)) := (min_le_right ..).trans (min_le_right ..)
  have kC := (le_div_iff₀ (by positivity : 0<8*(C+1))).mp sC
  have kP := (le_div_iff₀ (by positivity : 0<2*(P+1))).mp sP
  refine ⟨S,ss,min_le_left ..,by change C*(2*S)≤1/4; linarith only [kC,ss],?_⟩
  intro i
  have single : p i≤P := Finset.single_le_sum (fun j _ => pn j) (Finset.mem_univ i)
  change 2*p i*S≤π/6
  nlinarith only [kP,mul_le_mul_of_nonneg_right single ss.le,ss]

end KdVFull.Literature.LargeTime
