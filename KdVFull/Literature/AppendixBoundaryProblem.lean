module
public import KdVFull.Literature.AppendixResidual

@[expose] public section
noncomputable section
open Set Complex KdVFull.Static.CubicProfiles
namespace KdVFull.Literature.CC04

private theorem diffWave (r : ℂ) : D (wave r)=C r*wave r := by
  ext x
  simpa [D,wave,C,mul_comm] using (((hasDerivAt_id x).ofReal_comp.const_mul r).cexp).deriv
private theorem airyWave (r : ℂ) : K (wave r)=C (r+r^3)*wave r := by
  rw [K,diffWave,Dscale,diffWave,Dscale,Dscale,diffWave]
  ext x
  change r*Complex.exp _+r*(r*(r*Complex.exp _))=(r+r^3)*Complex.exp _
  ring

def primitiveWave (L a : ℝ) : S :=
  let q := rootWidth a
  let k := coeff L a
  C (k/rate a (-q))*wave (rate a (-q))+
    C ((1-k)/rate a q)*wave (rate a q)-C (1/lastRate a)*wave (lastRate a)

def appendixK1 (L a : ℝ) : S := C (-1/6)*(primitiveWave L a*primitiveWave L a)

theorem appendixK1_printed {L a : ℝ} (ha : a ∈ admissibleParameters L) (x : ℝ) :
    eval x (appendixK1 L a)=printedParticular a (rootWidth a) (coeff L a)
      (endpointWave (rate a (-rootWidth a)) x) (endpointWave (rate a (rootWidth a)) x)
      (lastTerm x a) := by
  obtain ⟨p,q,n⟩ := appendix_width ha
  rw [printed_particular_square p q n]
  simp only [appendixK1,primitiveWave,map_mul,map_sub,map_add,eval_const]
  change _ = -(_*Complex.exp _/_+_*Complex.exp _/_-Complex.exp _/_)^2/6
  simp only [show ∀ r, eval x (wave r)=Complex.exp (r*(x:ℂ)) from fun _ => rfl]
  ring

private theorem wave_rates {L a : ℝ} (ha : a∈admissibleParameters L) :
    (∀ b ∈ ({-rootWidth a,rootWidth a} : Set ℝ), rate a b+(rate a b)^3= -spectralParameter a) ∧
      lastRate a+(lastRate a)^3= -spectralParameter a := by
  obtain ⟨_,q,_⟩ := appendix_width ha
  constructor
  · intro b hb
    have e : b^2=3*a^2-1 := by
      rcases Set.mem_insert_iff.mp hb with e|e
      · rw [e,neg_sq]; exact q
      · rw [Set.mem_singleton_iff.mp e]; exact q
    apply Complex.ext
    · simp [rate,spectralParameter,pow_succ,Complex.mul_re,Complex.mul_im]; linear_combination b*e
    · simp [rate,spectralParameter,pow_succ,Complex.mul_re,Complex.mul_im]; linear_combination -3*a*e
  · apply Complex.ext <;> simp [lastRate,spectralParameter,pow_succ,Complex.mul_re,Complex.mul_im]
    ring

theorem appendixK1_equation {L a : ℝ} (ha : a∈admissibleParameters L) (x : ℝ) :
    eval x (K (appendixK1 L a))+2*spectralParameter a*eval x (appendixK1 L a)=
      -eval x (printedWave L a)*eval x (D (printedWave L a)) := by
  obtain ⟨qp,_,an⟩ := appendix_width ha
  let P := primitiveWave L a
  let y := printedWave L a
  have rn (b : ℝ) (p : b≠0) : rate a b≠0 := fun e =>
    p (by simpa [rate,Complex.mul_re] using congrArg Complex.re e)
  have zn : lastRate a≠0 := by simp [lastRate,an]
  have dy : D P=y := by
    ext t
    change eval t (D P)=eval t y
    simp only [P,y,primitiveWave,printedWave,D_sub,D_add,Dscale,diffWave,map_sub,map_add,map_mul,eval_const]
    field_simp [rn _ qp.ne',rn _ (neg_ne_zero.mpr qp.ne'),zn,Complex.ofReal_ne_zero.mpr an]
  obtain ⟨h,hz⟩ := wave_rates ha
  have ep : eval x (K P) = -spectralParameter a*eval x P := by
    simp only [P,primitiveWave,Ksub,Kadd,Kscale,airyWave,h _ (Set.mem_insert ..),
      h _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),hz,map_sub,map_add,map_mul,eval_const]
    ring
  have e : K (P*P)=2*P*K P+6*D P*D (D P) := by
    simp only [K,D_mul,D_add]; ring
  change eval x (K (C (-1/6)*(P*P)))+2*spectralParameter a*eval x (C (-1/6)*(P*P))=
    -eval x y*eval x (D y)
  rw [Kscale,e,dy]
  simp only [map_add,map_mul,eval_const,map_ofNat,ep]
  ring

/-- Literal expression (C.3) with its six-term (C.4)–(C.5) particular
solution and its printed signs at every spatial point. -/
def appendixZ (L a b : ℝ) (M : ℂ) : S :=
  let A := leftDecay L b
  let B := rightGrowth L b
  let v := eval 0 (appendixK1 L a)
  let d := (eval L (appendixK1 L a)-v)/(B-A)
  let w := wave (rate (-b) (-rootWidth b))
  let w' := wave (rate (-b) (rootWidth b))
  let η := star (coeff L b)
  appendixK1 L a+C (-v+d)*w-C d*w'+C M*(C η*w+C (1-η)*w'-wave (lastRate b))

theorem appendixZ_boundary {L a : ℝ} (ha : a∈admissibleParameters L) (b : ℝ) (M : ℂ) :
    eval L (appendixZ L a b M)=printedZRight L a b (eval L (appendixK1 L a)) M := by
  have ini := appendixK1_printed ha 0
  simp only [lastTerm,endpointWave,Complex.ofReal_zero,mul_zero,Complex.exp_zero] at ini
  simp only [appendixZ,printedZRight,rightValue,map_add,map_sub,map_mul,eval_const,ini]
  change _ = _ + M*(-eval L (wave (lastRate b))+_*eval L (wave _)+_*eval L (wave _))
  dsimp only [leftDecay,rightGrowth,lastTerm,endpointWave]
  simp only [show ∀ z, eval L (wave z)=Complex.exp (z*(L:ℂ)) from fun _ => rfl]
  ring

theorem appendixZ_residual {L a b : ℝ} (ha : a∈admissibleParameters L)
    (q : (rootWidth b)^2=3*b^2-1) (par : spectralParameter b= -2*spectralParameter a)
    (M : ℂ) (x : ℝ) :
    eval x (K (appendixZ L a b M))+2*spectralParameter a*eval x (appendixZ L a b M)+
      eval x (printedWave L a)*eval x (D (printedWave L a))=
      2*M*spectralParameter b*eval x (wave (lastRate b)) := by
  obtain ⟨roots,z⟩ := printed_C3_characteristic q
  have k := appendixK1_equation ha x
  have h1 := sub_eq_zero.mp (roots _ (Set.mem_insert ..))
  have h2 := sub_eq_zero.mp (roots _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have zl : lastRate b+(lastRate b)^3= -spectralParameter b := by linear_combination z
  simp only [appendixZ,Kadd,Ksub,Kscale,airyWave,h1,h2,zl,map_mul,map_add,map_sub,eval_const]
  rw [par] at *
  linear_combination k

/-- With b tied to λ as in Appendix C, the original displayed (C.3)
does not solve the inhomogeneous Dirichlet problem for any Mλ. -/
theorem appendix_C3_fails_BVP {L a b : ℝ} (hL : 0<L) (ha : a∈admissibleParameters L)
    (hb : 0<rootWidth b) (par : spectralParameter b= -2*spectralParameter a) (M : ℂ) :
    ¬ ((∀ x ∈ Ioo 0 L, eval x (K (appendixZ L a b M))+2*spectralParameter a*eval x (appendixZ L a b M)=
      -eval x (printedWave L a)*eval x (D (printedWave L a))) ∧ eval L (appendixZ L a b M)=0) := by
  rintro ⟨ode,bd⟩
  obtain ⟨_,q,an⟩ := appendix_width ha
  have s : spectralParameter a≠0 := by
    have nn : 4*(a:ℂ)^2-1≠0 := by
      intro e
      have v : 4*a^2-1=0 := by exact_mod_cast e
      nlinarith only [q,v,sq_nonneg (rootWidth a)]
    simp [spectralParameter,nn,an]
  have sb : spectralParameter b≠0 := par ▸ mul_ne_zero (by norm_num) s
  let x := L/2
  have hx : x∈Ioo 0 L := ⟨half_pos hL,half_lt_self hL⟩
  have e := appendixZ_residual ha (Real.sq_sqrt (Real.sqrt_pos.mp hb).le) par M x
  rw [ode x hx] at e
  have z : 2*M*spectralParameter b*eval x (wave (lastRate b))=0 := by linear_combination -e
  have nz : eval x (wave (lastRate b))≠0 := Complex.exp_ne_zero _
  have zero := (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_right nz)).resolve_right sb)).resolve_left (by norm_num)
  rw [appendixZ_boundary ha,printed_C3_right hL hb,zero,zero_mul,add_zero] at bd
  exact interpolation_residual_ne hL ha hb bd

end KdVFull.Literature.CC04
