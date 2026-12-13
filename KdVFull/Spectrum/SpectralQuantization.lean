module
public import KdVFull.Spectrum.OverdeterminedRoots
public import KdV.Spectrum.Length
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.ComputeDegree

@[expose] public section
noncomputable section
open Set Polynomial Complex
namespace KdVFull.Spectrum

abbrev charRoot (lam z : ℂ) := z+z^3 = -lam
abbrev pureRoot (lam : ℂ) (a : ℝ) := charRoot lam ((a:ℂ)*I)

private theorem cubic_roots (lam : ℂ) :
    ∃ z w v : ℂ, charRoot lam z ∧ charRoot lam w ∧ charRoot lam v ∧
      z+w+v=0 ∧ z*w+z*v+w*v=1 := by
  let P : ℂ[X] := X^3+X+C lam
  have deg : P.degree = 3 := by dsimp [P]; compute_degree!
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root P (by rw [deg]; decide)
  have zRoot : charRoot lam z := by
    change P.eval z = 0 at hz
    simp [P] at hz
    unfold charRoot
    linear_combination hz
  let Q : ℂ[X] := X^2+C z*X+C (z^2+1)
  have qdeg : Q.degree = 2 := by dsimp [Q]; compute_degree!
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_root Q (by rw [qdeg]; decide)
  change Q.eval w = 0 at hw
  simp only [Q,eval_add,eval_pow,eval_X,eval_mul,eval_C] at hw
  refine ⟨z,w,-z-w,zRoot,?_,?_,by ring,?_⟩
  · unfold charRoot at *
    linear_combination zRoot+(w-z)*hw
  · unfold charRoot at *
    linear_combination zRoot+(-2*z-w)*hw
  · linear_combination -hw

private theorem roots_distinct {L : ℝ} (hL : 0 < L) {lam : ℂ} (M : OverdeterminedMode L lam)
    {z w v : ℂ} (hz : charRoot lam z) (hw : charRoot lam w)
    (s : z+w+v=0) (e : z*w+z*v+w*v=1) : z ≠ w ∧ z ≠ v ∧ w ≠ v := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    apply M.simple_roots hL hz
    linear_combination 2*z*s-e
  · rintro rfl
    apply M.simple_roots hL hz
    linear_combination 2*z*s-e
  · rintro rfl
    apply M.simple_roots hL hw
    linear_combination 2*w*s-e

private theorem reorder {P : ℝ → Prop} {a b c : ℝ} (pa : P a) (pb : P b) (pc : P c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (s : a+b+c=0) (q : a*b+a*c+b*c = -1) :
    ∃ x y z : ℝ, x < y ∧ y < z ∧ P x ∧ P y ∧ P z ∧ x+y+z=0 ∧ x*y+x*z+y*z = -1 := by
  rcases lt_or_gt_of_ne ab with h₁|h₁ <;> rcases lt_or_gt_of_ne ac with h₂|h₂ <;>
    rcases lt_or_gt_of_ne bc with h₃|h₃
  all_goals first
    | exact ⟨a,b,c,h₁,h₃,pa,pb,pc,s,q⟩
    | exact ⟨a,c,b,h₂,h₃,pa,pc,pb,by linarith,by linear_combination q⟩
    | exact ⟨b,a,c,h₁,h₂,pb,pa,pc,by linarith,by linear_combination q⟩
    | exact ⟨b,c,a,h₃,h₂,pb,pc,pa,by linarith,by linear_combination q⟩
    | exact ⟨c,a,b,h₂,h₁,pc,pa,pb,by linarith,by linear_combination q⟩
    | exact ⟨c,b,a,h₃,h₁,pc,pb,pa,by linarith,by linear_combination q⟩

/-- Vieta and the equal boundary multipliers force every root to be
purely imaginary and simple, even for a priori complex eigenvalues. -/
theorem OverdeterminedMode.ordered_roots {L : ℝ} (hL : 0 < L) {lam : ℂ}
    (M : OverdeterminedMode L lam) :
    ∃ a b c : ℝ, a < b ∧ b < c ∧ pureRoot lam a ∧ pureRoot lam b ∧ pureRoot lam c ∧
      a+b+c=0 ∧ a*b+a*c+b*c = -1 := by
  obtain ⟨z,w,v,hz,hw,hv,s,e⟩ := cubic_roots lam
  have same {r u : ℂ} (hr : charRoot lam r) (hu : charRoot lam u) : r.re = u.re := by
    have eq := congrArg norm (M.equal_multipliers hL hr hu)
    simp only [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero] at eq
    exact mul_right_cancel₀ hL.ne' (Real.exp_injective eq)
  have zw := same hz hw
  have zv := same hz hv
  have rs := congrArg Complex.re s
  simp only [Complex.add_re,Complex.zero_re] at rs
  have zr : z.re=0 := by linarith
  have wr := zw.symm.trans zr
  have vr := zv.symm.trans zr
  have ofIm (u : ℂ) (r : u.re=0) : (u.im:ℂ)*I = u := by
    exact Complex.ext (by simp [Complex.mul_re,r]) (by simp [Complex.mul_im])
  obtain ⟨ne₁,ne₂,ne₃⟩ := roots_distinct hL M hz hw s e
  have inj {u t : ℂ} (U : u.re=0) (V : t.re=0) (hne : u≠t) : u.im ≠ t.im :=
    fun h => hne (Complex.ext (U.trans V.symm) h)
  apply reorder (P := pureRoot lam) (a := z.im) (b := w.im) (c := v.im)
  · simpa only [pureRoot,ofIm z zr] using hz
  · simpa only [pureRoot,ofIm w wr] using hw
  · simpa only [pureRoot,ofIm v vr] using hv
  · exact inj zr wr ne₁
  · exact inj zr vr ne₂
  · exact inj wr vr ne₃
  · simpa only [Complex.add_im,Complex.zero_im] using congrArg Complex.im s
  · have q := congrArg Complex.re e
    simp only [Complex.add_re,Complex.mul_re,zr,wr,vr,zero_mul,zero_sub,Complex.one_re] at q
    linarith

private theorem gap_quantized {L : ℝ} (hL : 0 < L) {lam : ℂ} (M : OverdeterminedMode L lam)
    {a b : ℝ} (ha : pureRoot lam a) (hb : pureRoot lam b) (hab : a<b) :
    ∃ k : ℕ, 0 < k ∧ (b-a)*L = 2*Real.pi*k := by
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (M.equal_multipliers hL hb ha)
  have eq := congrArg Complex.im hm
  simp [Complex.mul_im,Complex.mul_re] at eq
  have val : (b-a)*L = 2*Real.pi*(m:ℝ) := by linear_combination eq
  have hp : 0 < (b-a)*L := mul_pos (sub_pos.mpr hab) hL
  rw [val] at hp
  have hmpos : 0 < m := by exact_mod_cast (pos_of_mul_pos_right hp (by positivity))
  refine ⟨m.toNat,by omega,?_⟩
  have cast : (m.toNat:ℝ) = (m:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hmpos.le)
  rwa [cast]

/-- Necessity of the arithmetic critical-length condition for every
nonzero classical mode of the overdetermined KdV differential operator. -/
theorem OverdeterminedMode.critical_length {L : ℝ} (hL : 0 < L) {lam : ℂ}
    (M : OverdeterminedMode L lam) :
    ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ L=KdV.Spectrum.length k l ∧ (k=l → lam=0) := by
  obtain ⟨a,b,c,ab,bc,ra,rb,rc,s,q⟩ := M.ordered_roots hL
  obtain ⟨k,hk,ek⟩ := gap_quantized hL M ra rb ab
  obtain ⟨l,hl,el⟩ := gap_quantized hL M rb rc bc
  refine ⟨k,l,hk,hl,?_,?_⟩
  · have gap : (b-a)^2+(b-a)*(c-b)+(c-b)^2 = 3 := by
      linear_combination (a+b+c)*s - 3*q
    have scale : 3*L^2 = (2*Real.pi)^2*((k:ℝ)^2+k*l+(l:ℝ)^2) := calc
      _ = ((b-a)*L)^2+((b-a)*L)*((c-b)*L)+((c-b)*L)^2 := by rw [← gap]; ring
      _ = _ := by rw [ek,el]; ring
    let r := Real.sqrt ((KdV.Spectrum.form k l:ℝ)/3)
    have rs : r^2=((k:ℝ)^2+k*l+(l:ℝ)^2)/3 := by
      dsimp [r,KdV.Spectrum.form]; rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    change L = 2*Real.pi*r
    have squares : L^2=(2*Real.pi*r)^2 := by
      linear_combination scale/3 - (2*Real.pi)^2*rs
    nlinarith [show 0 ≤ 2*Real.pi*r by dsimp [r]; positivity, mul_self_pos.mpr hL.ne']
  · intro eq
    rw [eq,← el] at ek
    have he := mul_right_cancel₀ hL.ne' ek
    have z : b=0 := by linarith
    simpa [pureRoot,charRoot,z] using rb.symm

end KdVFull.Spectrum
