module
public import KdVFull.Literature.LargeTimeCorrection
public import KdVFull.Endpoints.NonunitClassification

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1400000
open KdV Set
namespace KdVFull.Literature.LargeTime

variable {L T : ℝ}

def terminalEnergy (hL : 0<L) (hT : 0<T) :=
  evalEnergy hL.le hT.le ⟨T,hT.le,le_rfl⟩

def boundaryResponse (hL : 0<L) (hT : 0<T) :=
  (Spectrum.observationResponse hL hT).data.comp
    (ContinuousLinearMap.inr ℝ (IntervalL2 L) (IntervalL2 T))

/-- A returning linear control, and bounded linear variations of its first-
and second-order controls. All four conditions involve the linear response
and the quadratic Duhamel operator alone. -/
structure SecondOrderControlFrame (hL : 0<L) (hT : 0<T) where
  u₀ : IntervalL2 T
  v₀ : IntervalL2 T
  P : IntervalL2 L →L[ℝ] IntervalL2 T
  J : IntervalL2 L →L[ℝ] IntervalL2 T
  returns : terminalEnergy hL hT (boundaryResponse hL hT u₀)=0
  variationsReturn : ∀ s, terminalEnergy hL hT (boundaryResponse hL hT (P s))=0
  base : terminalEnergy hL hT (secondOrder (Spectrum.observationResponse hL hT) u₀ v₀)=0
  right : ∀ s, let C := boundaryResponse hL hT
    let B := (Spectrum.observationResponse hL hT).duhamel
    terminalEnergy hL hT (C (J s)+B (C u₀) (C (P s))+B (C (P s)) (C u₀))=s

/-- Controls of size at most K r reach every pair of endpoints of total norm
less than κ r². No nonlinear reachable-set or controllability input occurs. -/
theorem quadratic_control_ball (hL : 0<L) (hT : 0<T) (F₀ : SecondOrderControlFrame hL hT) :
    ∃ K > (0:ℝ), ∃ κ > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ r, 0<r → r<r₀ →
      ∀ (x t : IntervalL2 L), ‖x‖+‖t‖<κ*r^2 →
      ∃ u : IntervalL2 T, ‖u‖≤K*r ∧ Endpoints.nguyenReach L T x u t := by
  let F := Spectrum.observationResponse hL hT
  let E := terminalEnergy hL hT
  let C := boundaryResponse hL hT
  let B := F.duhamel
  let I := F.data.comp (ContinuousLinearMap.inl ℝ (IntervalL2 L) (IntervalL2 T))
  let a := C F₀.u₀
  let A := C.comp F₀.P
  obtain ⟨δ,hδ,solve⟩ := normalized_correction E B a (C F₀.v₀) A (C.comp F₀.J)
    F₀.base F₀.right
  let H := 1+‖E‖
  let K := ‖F₀.u₀‖+‖F₀.P‖*H+(‖F₀.v₀‖+‖F₀.J‖*H)+1
  have hH : 0≤H := by dsimp [H]; positivity
  have hK : 0<K := by dsimp [K]; positivity
  let κ := δ/(1+‖I‖)
  have hκ : 0<κ := div_pos hδ (by positivity)
  have κeq : κ*(1+‖I‖)=δ := div_mul_cancel₀ _ (by positivity)
  have κδ : κ≤δ := by nlinarith [mul_nonneg hκ.le (norm_nonneg I)]
  have κI : ‖I‖*κ<δ := by nlinarith only [κeq,hκ]
  refine ⟨K,hK,κ,hκ,min 1 δ,lt_min zero_lt_one hδ,?_⟩
  intro r hr hr₀ x t small
  have hr1 := hr₀.trans_le (min_le_left ..)
  have hrδ := hr₀.trans_le (min_le_right ..)
  have rr : 0<r^2 := sq_pos_of_pos hr
  let b := (r^2)⁻¹ • I x
  let h := (r^2)⁻¹ • t
  have smallx : ‖x‖<κ*r^2 := by linarith [norm_nonneg t]
  have smallt : ‖t‖<κ*r^2 := by linarith [norm_nonneg x]
  have bh : ‖b‖<δ := by
    rw [show ‖b‖=(r^2)⁻¹*‖I x‖ by simp [b,norm_smul]]
    rw [inv_mul_eq_div,div_lt_iff₀ rr]
    calc
      _ ≤ ‖I‖*‖x‖ := I.le_opNorm x
      _ ≤ ‖I‖*(κ*r^2) := by gcongr
      _ < _ := by simpa only [mul_assoc] using mul_lt_mul_of_pos_right κI rr
  have hh : ‖h‖<δ := by
    rw [show ‖h‖=(r^2)⁻¹*‖t‖ by simp [h,norm_smul]]
    rw [inv_mul_eq_div,div_lt_iff₀ rr]
    exact smallt.trans_le (mul_le_mul_of_nonneg_right κδ rr.le)
  obtain ⟨s,z,sn,ez,correction⟩ := solve r b h (by rwa [abs_of_pos hr]) bh hh
  let u₁ := F₀.u₀+F₀.P s
  let u₂ := F₀.v₀+F₀.J s
  let u := r • u₁+r^2 • u₂
  let y := r • C u₁+r^2 • z
  have cu : C u₁=a+A s := C.map_add .. 
  have first : E (C u₁)=0 := by
    rw [cu,map_add,show E a=0 from F₀.returns,show E (A s)=0 from F₀.variationsReturn s,add_zero]
  have sy : y=r • (a+A s+r • z) := by
    change r • C u₁+r^2 • z=_
    rw [cu,smul_add r (a+A s) _,smul_smul,pow_two]
  have sy₂ : B y y=r^2 • B (a+A s+r • z) (a+A s+r • z) := by
    simp only [sy,map_smul,smul_apply,smul_smul,pow_two]
  have sb : r^2 • b=I x := by simp [b,smul_smul,rr.ne']
  have se : r^2 • h=t := by simp [h,smul_smul,rr.ne']
  have du : F.data (x,u)=I x+C u := by
    have e : (x,u)=(x,(0:IntervalL2 T))+((0:IntervalL2 L),u) := by simp
    exact (congrArg F.data e).trans (F.data.map_add ..)
  have mild : y=F.data (x,u)+B y y := by
    have scaled := congrArg (fun d => r^2 • d) correction
    simp only [smul_add] at scaled
    change r^2 • z=r^2 • b+r^2 • C F₀.v₀+r^2 • C (F₀.J s)+
      r^2 • B (a+A s+r • z) (a+A s+r • z) at scaled
    rw [sb] at scaled
    let Q := r^2 • B (a+A s+r • z) (a+A s+r • z)
    have c₂ : C u= r • C u₁ + (r^2 • C F₀.v₀+r^2 • C (F₀.J s)) := by
      simp only [u,u₂,map_add,map_smul,smul_add]
    apply Eq.trans _ (congrArg₂ (·+·) du.symm sy₂.symm)
    change r • C u₁+r^2 • z=(I x+C u)+Q
    calc
      _ = r • C u₁+(I x+r^2 • C F₀.v₀+r^2 • C (F₀.J s)+Q) := congrArg (_+·) scaled
      _ = (I x+(r • C u₁+(r^2 • C F₀.v₀+r^2 • C (F₀.J s))))+Q := by abel
      _ = _ := congrArg (fun k => (I x+k)+Q) c₂.symm
  have terminal : E y=t := by
    change E (r • C u₁+r^2 • z)=t
    rw [map_add,map_smul,map_smul,first,smul_zero,zero_add,ez,se]
  have u₁n : ‖u₁‖ ≤ ‖F₀.u₀‖+‖F₀.P‖*H := by
    exact (norm_add_le ..).trans (add_le_add le_rfl ((F₀.P.le_opNorm s).trans
      (mul_le_mul_of_nonneg_left sn (norm_nonneg _))))
  have u₂n : ‖u₂‖ ≤ ‖F₀.v₀‖+‖F₀.J‖*H := by
    exact (norm_add_le ..).trans (add_le_add le_rfl ((F₀.J.le_opNorm s).trans
      (mul_le_mul_of_nonneg_left sn (norm_nonneg _))))
  have un : ‖u‖≤K*r := by
    have hnorm := norm_add_le (r • u₁) (r^2 • u₂)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos rr] at hnorm
    have r2 : r^2≤r := by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hr1.le)]
    dsimp only [K]
    nlinarith only [hnorm,mul_le_mul_of_nonneg_right r2 (norm_nonneg u₂),
      mul_le_mul_of_nonneg_left u₁n hr.le,mul_le_mul_of_nonneg_left u₂n hr.le,hr]
  refine ⟨u,un,energyCurve y,(F.energy_of_mild mild).nguyen hL,?_⟩
  change y.val.1 (projIcc 0 T hT.le T)=t
  rw [projIcc_of_mem hT.le (Set.right_mem_Icc.mpr hT.le)]
  exact terminal

theorem exact_of_second_order_frame (hL : 0<L) (hT : 0<T) (F₀ : SecondOrderControlFrame hL hT) :
    Endpoints.exactSumBall (Endpoints.nguyenReach L T) := by
  obtain ⟨K,hK,κ,hκ,r₀,hr₀,solve⟩ := quadratic_control_ball hL hT F₀
  intro η hη
  let r := min r₀ (η/K)/2
  have small : min r₀ (η/K)>0 := lt_min hr₀ (div_pos hη hK)
  have hr : 0<r := half_pos small
  have hr₁ : r<r₀ := (half_lt_self small).trans_le (min_le_left ..)
  have hr₂ : r<η/K := (half_lt_self small).trans_le (min_le_right ..)
  refine ⟨κ*r^2,mul_pos hκ (sq_pos_of_pos hr),?_⟩
  intro x t h
  obtain ⟨u,un,reach⟩ := solve r hr hr₁ x t h
  exact ⟨u,un.trans_lt (by simpa only [mul_comm] using (lt_div_iff₀ hK).mp hr₂),reach⟩

end KdVFull.Literature.LargeTime
