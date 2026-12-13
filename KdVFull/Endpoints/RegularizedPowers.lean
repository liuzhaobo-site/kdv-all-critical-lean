module
public import KdVFull.Endpoints.ResolventCore

@[expose] public section
noncomputable section
open Set Filter MeasureTheory KdV
open scoped Topology
namespace KdVFull.Endpoints
variable {L : ℝ} (hL : 0<L)
local notation "R" => complexPositiveResolvent hL 1
local notation "S" => (1 - R)

/-- Resolvent-regularized evaluation of the symbol z^s. For s=m+α,
0<α<1, the bounded symbol is z^s/(1+z)^(m+1). The regularizing
factor is nonzero at zero, allowing a nontrivial differential kernel. -/
def regularizedPositiveGraph (s : ℝ) : Set (IntervalCL2 L × IntervalCL2 L) :=
  let m := ⌊s⌋₊
  if s=(m:ℝ) then {p | (R^m) p.2=(S^m) p.1}
  else {p | (R^(m+1)) p.2=regularizedFraction hL (s-m) ((S^m) p.1)}

private theorem inject_shift_pow (m : ℕ) : Function.Injective (R^m) := by
  induction m with
  | zero => simpa using (Function.injective_id (α:=IntervalCL2 L))
  | succ m ih =>
    intro x y e
    rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp] at e
    exact ih (shift_injective hL e)

private theorem comp_comm {A B : IntervalCL2 L →L[ℂ] IntervalCL2 L} (h : Commute A B)
    (x : IntervalCL2 L) : A (B x)=B (A x) := DFunLike.congr_fun h.eq x

set_option maxHeartbeats 900000 in
/-- Equality of the closed Balakrishnan graph with the full regularized
graph, in both directions, on the full complex state space. -/
theorem regularized_equals_closed_power {s : ℝ} (hs : 0≤s) :
    closure (positivePowerCore hL s)=regularizedPositiveGraph hL s := by
  let m := ⌊s⌋₊
  by_cases eq : s=(⌊s⌋₊:ℝ)
  · ext p
    dsimp only [regularizedPositiveGraph]
    rw [ite_eq_left eq]
    change (p.1,p.2) ∈ closure (positivePowerCore hL s) ↔ _
    conv_lhs => rw [eq]
    exact (positive_power_nat hL m ..).trans (iterate_iff_regularized hL ..)
  · let α := s-(m:ℝ)
    have ha : α∈Ioo 0 1 := ⟨sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le hs) (Ne.symm eq)),
      by dsimp [α,m]; linarith [Nat.lt_floor_add_one s]⟩
    let B := (regularizedFraction hL α)*(S^m)
    have char : regularizedPositiveGraph hL s={p | (R^(m+1)) p.2=B p.1} := by
      simp only [regularizedPositiveGraph,ite_eq_right eq]; rfl
    rw [char]
    apply Set.Subset.antisymm
    · apply closure_minimal _ (isClosed_eq ((R^(m+1)).continuous.comp continuous_snd)
        (B.continuous.comp continuous_fst))
      intro p hp
      rw [positivePowerCore,ite_eq_right eq] at hp
      obtain ⟨u,f,g,h,_,e⟩ := hp
      change (R^(m+1)) p.2=B p.1
      rw [e]
      exact fractional_regularization hL ha g h
    · rintro ⟨x,y⟩ (H : (R^(m+1)) y=B x)
      apply mem_closure_of_tendsto ((scaledShift_power_limit hL (m+1) x).prodMk_nhds
        (scaledShift_power_limit hL (m+1) y))
      apply Eventually.of_forall
      intro n
      let J := scaledShift hL n
      have jr : Commute J R := scaledShift_commute hL n zero_lt_one
      have js := (Commute.one_right J).sub_right jr
      have jb : Commute J B := (shift_fraction_commute hL ha n).mul_right (js.pow_right m)
      have eqn : (R^(m+1)) ((J^(m+1)) y)=B ((J^(m+1)) x) := by
        calc
          _ = (J^(m+1)) ((R^(m+1)) y) := (comp_comm ((jr.pow_left (m+1)).pow_right (m+1)) y).symm
          _ = _ := (congrArg (fun v => (J^(m+1)) v) H).trans (comp_comm (jb.pow_left (m+1)) x)
      obtain ⟨f,it⟩ := scaledShift_range hL n (m+1) x
      have split {a b : IntervalCL2 L} (k : ℕ) (v : KdVComplexIterate L (k+1) a b) :
          ∃ u, KdVComplexIterate L k a u ∧ ComplexOperatorGraph L u b := by
        induction k generalizing a with
        | zero => obtain ⟨u,p,rfl⟩ := v; exact ⟨a,rfl,p⟩
        | succ k ih =>
          obtain ⟨u,g,w⟩ := v
          obtain ⟨j,h,k'⟩ := ih w
          exact ⟨j,⟨u,g,h⟩,k'⟩
      obtain ⟨u,hu,hf⟩ := split m it
      rw [positivePowerCore,ite_eq_right eq]
      refine ⟨u,f,hu,hf,positive_fraction_integrable hL ha hf,?_⟩
      exact inject_shift_pow hL (m+1) (eqn.trans (fractional_regularization hL ha hu hf).symm)

end KdVFull.Endpoints
