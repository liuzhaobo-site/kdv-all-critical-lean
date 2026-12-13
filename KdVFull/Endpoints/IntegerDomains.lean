module
public import KdVFull.Endpoints.RealPowerGraph

@[expose] public section
noncomputable section
open Set KdV MeasureTheory
namespace KdVFull.Endpoints
variable {L : ℝ} (hL : 0 < L)
local notation "R" => complexPositiveResolvent hL 1
local notation "S" => (1 - complexPositiveResolvent hL 1)

private theorem split_state (x : IntervalCL2 L) (m : ℕ) : ∃ v, x=(S^m) x+R v := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨(S^m) x+v,?_⟩
    rw [pow_succ',mul_apply_eq_comp,map_add]
    change x = (S^m) x-R ((S^m) x)+(R ((S^m) x)+R v)
    calc
      _ = (S^m) x+R v := hv
      _ = _ := by abel

/-- Bounded equations for the true m-fold differential graph, including
the converse and the case of a nontrivial zero eigenspace. -/
theorem iterate_iff_regularized (m : ℕ) (x f : IntervalCL2 L) :
    KdVComplexIterate L m x f ↔ (R^m) f=(S^m) x := by
  refine ⟨iterated_regularization hL,?_⟩
  induction m generalizing x with
  | zero => simpa [KdVComplexIterate] using (fun h : f=x => h.symm)
  | succ m ih =>
    intro e
    obtain ⟨v,hv⟩ := split_state hL x (m+1)
    let b := (R^m) f+v
    have xb : x=R b := by rw [hv,←e,pow_succ',mul_apply_eq_comp]; exact (map_add R _ _).symm
    let u := b-x
    have g : ComplexOperatorGraph L x u := by
      rw [complexPositive_graph hL zero_lt_one,one_smul]
      simpa only [u,add_sub_cancel] using xb
    refine ⟨u,g,ih u (shift_injective hL ?_)⟩
    have a : Commute R S := (Commute.one_right _).sub_right (Commute.refl _)
    calc
      R ((R^m) f) = (S^(m+1)) x := by simpa only [pow_succ',mul_apply_eq_comp] using e
      _ = (S^m) (R u) := by rw [one_shift_on_graph hL g,pow_succ,mul_apply_eq_comp]
      _ = R ((S^m) u) := (DFunLike.congr_fun (a.pow_right m).eq u).symm

include hL in
theorem integer_graph_closed (m : ℕ) :
    IsClosed {p : IntervalCL2 L × IntervalCL2 L | KdVComplexIterate L m p.1 p.2} := by
  simp only [iterate_iff_regularized hL]
  exact isClosed_eq ((R^m).continuous.comp continuous_snd) ((S^m).continuous.comp continuous_fst)

theorem positive_power_nat (m : ℕ) (x f : IntervalCL2 L) :
    (x,f) ∈ closure (positivePowerCore hL (m:ℝ)) ↔ KdVComplexIterate L m x f := by
  simp only [positivePowerCore,Nat.floor_natCast,ite_true,(integer_graph_closed hL m).closure_eq]
  rfl

private theorem split_iterate {x f : IntervalCL2 L} (a b : ℕ) (h : KdVComplexIterate L (a+b) x f) :
    ∃ u, KdVComplexIterate L a x u ∧ KdVComplexIterate L b u f := by
  induction a generalizing x with
  | zero => exact ⟨x,rfl,by simpa using h⟩
  | succ a ih =>
    rw [Nat.succ_add] at h
    obtain ⟨v,g,k⟩ := h
    obtain ⟨u,q,w⟩ := ih k
    exact ⟨u,⟨v,g,q⟩,w⟩

/-- Domain inclusion D(A^m) ⊆ D(A^s) for every integer m≥s≥0 and
every physical length. The input is an arbitrary operator-domain vector. -/
theorem integer_domain_in_power {m : ℕ} {s : ℝ} (hs : 0≤s) (hm : s≤(m:ℝ))
    {x f : IntervalCL2 L} (h : KdVComplexIterate L m x f) :
    ∃ z, (x,z) ∈ closure (positivePowerCore hL s) := by
  let n := ⌊s⌋₊
  have hn : (n:ℝ) ≤ s := Nat.floor_le hs
  by_cases e : s=(⌊s⌋₊:ℝ)
  · have le : n≤m := by exact_mod_cast hn.trans hm
    obtain ⟨v,hv,_⟩ := split_iterate n (m-n) ((Nat.add_sub_of_le le).symm ▸ h)
    exact ⟨v,(e ▸ (positive_power_nat hL n x v)).mpr hv⟩
  · let α := s-(n:ℝ)
    have ha : α ∈ Ioo 0 1 := ⟨sub_pos.mpr (lt_of_le_of_ne hn (Ne.symm e)),
      by dsimp [α,n]; linarith [Nat.lt_floor_add_one s]⟩
    have le : n<m := by exact_mod_cast (lt_of_le_of_ne hn (Ne.symm e)).trans_le hm
    obtain ⟨v,hv,w⟩ := split_iterate n (m-n) ((Nat.add_sub_of_le le.le).symm ▸ h)
    have pos : 0 < m-n := by omega
    obtain ⟨k,ek⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [ek] at w
    obtain ⟨g,hg,_⟩ := w
    refine ⟨positiveFraction hL α g,subset_closure ?_⟩
    rw [positivePowerCore,ite_eq_right e]
    exact ⟨v,g,hv,hg,positive_fraction_integrable hL ha hg,rfl⟩

end KdVFull.Endpoints
