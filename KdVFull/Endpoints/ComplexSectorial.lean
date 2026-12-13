module
public import KdVFull.Endpoints.ComplexEvolution
public import KdVFull.Endpoints.ResolventCore
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section
noncomputable section
open Set Filter KdV
open scoped Topology InnerProductSpace
namespace KdVFull.Endpoints

private theorem positive_disk {z : ℂ} (hz : 0<z.re) : ∃ r : ℝ, 0<r ∧ ‖(r:ℂ)-z‖<r := by
  let r := (‖z‖^2+1)/(2*z.re)
  have hr : 0<r := by dsimp [r]; positivity
  have he : r*(2*z.re)=‖z‖^2+1 := div_mul_cancel₀ _ (by positivity)
  refine ⟨r,hr,(sq_lt_sq₀ (norm_nonneg _) hr.le).mp ?_⟩
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  nlinarith only [he,Complex.sq_norm_sub_sq_re z]

private theorem graph_norm_bound {L : ℝ} (hL : 0<L) {z : ℂ} (hz : 0<z.re)
    {x f : IntervalCL2 L} (H : ComplexSobolevKdVGraph L x f) :
    ‖x‖ ≤ ‖z • x+f‖/z.re := by
  apply (le_div_iff₀ hz).mpr
  rcases (norm_nonneg x).eq_or_lt with hx|hx
  · rw [←hx,zero_mul]; exact norm_nonneg _
  apply le_of_mul_le_mul_right _ hx
  have h := re_inner_le_norm (𝕜 := ℂ) (z • x+f) x
  rw [inner_add_left] at h
  have he : (⟪z • x,x⟫_ℂ).re=z.re*‖x‖^2 := by
    rw [inner_smul_left,inner_self_eq_norm_sq_to_K]; norm_cast; simp [Complex.mul_re,pow_two]
  change (⟪z • x,x⟫_ℂ).re+(⟪f,x⟫_ℂ).re≤_ at h
  rw [he] at h
  nlinarith only [h,(complex_maximal_accretive hL).1 _ _ H]

/-- Every point of the open right half-plane yields the genuine, everywhere
defined complex-linear inverse of z+A, at every positive length. -/
theorem complex_right_resolvent {L : ℝ} (hL : 0<L) {z : ℂ} (hz : 0<z.re) :
    ∃ B : IntervalCL2 L →L[ℂ] IntervalCL2 L, ‖B‖≤1/z.re ∧
      ∀ b x, ComplexSobolevKdVGraph L x (b-z • x) ↔ x=B b := by
  obtain ⟨r,hr,hd⟩ := positive_disk hz
  let R := complexPositiveResolvent hL r
  let w := (r:ℂ)-z
  have hw : ‖w • R‖<1 := by
    rw [norm_smul]
    calc
      _ ≤ ‖w‖*r⁻¹ := mul_le_mul_of_nonneg_left (complexPositive_bound hL hr) (norm_nonneg _)
      _ < 1 := by rw [← div_eq_mul_inv,div_lt_one hr]; exact hd
  obtain ⟨U,hU⟩ := isUnit_one_sub_of_norm_lt_one hw
  let V : IntervalCL2 L →L[ℂ] IntervalCL2 L := ↑U⁻¹
  have applyU (x : IntervalCL2 L) : U.val x=x-w • R x := by rw [hU]; rfl
  have back (x : IntervalCL2 L) : V (U.val x)=x :=
    DFunLike.congr_fun (show V*U.val=1 from U.inv_val) x
  have front (b : IntervalCL2 L) : U.val (V b)=b :=
    DFunLike.congr_fun (show U.val*V=1 from U.val_inv) b
  let B := R.comp V
  have eq (b x : IntervalCL2 L) : ComplexSobolevKdVGraph L x (b-z • x) ↔ x=B b := by
    rw [←complexOperatorGraph_iff_sobolev hL,complexPositive_graph hL hr]
    have cx : (r:ℂ) • x=r • x := by
      simpa only [Complex.real_smul,mul_one] using (smul_one_smul ℂ r x)
    have alg : r • x+(b-z • x)=b+w • x := by
      rw [show w • x=(r:ℂ) • x-z • x by rw [←sub_smul],cx]; abel
    rw [alg]
    constructor
    · intro hx
      have e : U.val (b+w • x)=b := by rw [applyU,←hx]; abel
      have hq := congrArg V e
      rw [back] at hq
      exact hx.trans (congrArg R hq)
    · intro hx
      have hq := front b
      rw [applyU] at hq
      have hg : V b=b+w • x := by
        rw [hx]
        change V b=b+w • R (V b)
        exact (sub_eq_iff_eq_add.mp hq)
      exact hx.trans (congrArg R hg)
  refine ⟨B,B.opNorm_le_bound (by positivity) (fun b => ?_),eq⟩
  have d := graph_norm_bound hL hz ((eq b _).mpr rfl)
  rw [add_sub_cancel] at d
  convert d using 1; ring

/-- Total representative of the right-half-plane resolvent. Its values on
the open half-plane are uniquely determined by the PDE graph. -/
def rightResolvent {L : ℝ} (hL : 0<L) (z : ℂ) : IntervalCL2 L →L[ℂ] IntervalCL2 L :=
  if hz : 0<z.re then (complex_right_resolvent hL hz).choose else 0

theorem rightResolvent_bound {L : ℝ} (hL : 0<L) {z : ℂ} (hz : 0<z.re) :
    ‖rightResolvent hL z‖≤1/z.re := by
  simpa only [rightResolvent,dite_eq_left hz] using (complex_right_resolvent hL hz).choose_spec.1

theorem rightResolvent_graph {L : ℝ} (hL : 0<L) {z : ℂ} (hz : 0<z.re) (b x : IntervalCL2 L) :
    ComplexSobolevKdVGraph L x (b-z • x) ↔ x=rightResolvent hL z b := by
  simpa only [rightResolvent,dite_eq_left hz] using (complex_right_resolvent hL hz).choose_spec.2 b x

theorem rightResolvent_ofReal {L : ℝ} (hL : 0<L) {r : ℝ} (hr : 0<r) :
    rightResolvent hL r=complexPositiveResolvent hL r := by
  ext1 b
  symm
  apply (rightResolvent_graph hL (z := r) hr ..).mp
  apply (complexOperatorGraph_iff_sobolev hL ..).mp
  have cx (x : IntervalCL2 L) : (r:ℂ) • x=r • x := by
    simpa only [Complex.real_smul,mul_one] using (smul_one_smul ℂ r x)
  rw [cx]
  exact complexPositive_solves hL hr b

theorem rightResolvent_identity {L : ℝ} (hL : 0<L) {w z : ℂ} (hw : 0<w.re) (hz : 0<z.re) :
    rightResolvent hL w-rightResolvent hL z=
      (z-w) • ((rightResolvent hL w)*(rightResolvent hL z)) := by
  ext1 b
  let x := rightResolvent hL z b
  have G := (rightResolvent_graph hL hz b x).mpr rfl
  have eq : x=rightResolvent hL w (b+(w-z) • x) := by
    apply (rightResolvent_graph hL hw ..).mp
    rw [show b+(w-z) • x-w • x=b-z • x by rw [sub_smul]; abel]
    exact G
  rw [map_add,map_smul] at eq
  change rightResolvent hL w b-x=(z-w) • rightResolvent hL w x
  rw [show z-w= -(w-z) by abel,neg_smul]
  calc
    _ = rightResolvent hL w b-(rightResolvent hL w b+(w-z) • rightResolvent hL w x) :=
      congrArg (fun v => rightResolvent hL w b-v) eq
    _ = _ := by abel

theorem rightResolvent_continuousAt {L : ℝ} (hL : 0<L) {z : ℂ} (hz : 0<z.re) :
    ContinuousAt (rightResolvent hL) z := by
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hpos : ∀ᶠ w : ℂ in 𝓝 z, 0<w.re := Complex.continuous_re.continuousAt (Ioi_mem_nhds hz)
  have maj : ContinuousAt (fun w : ℂ => ‖z-w‖*(1/w.re)*‖rightResolvent hL z‖) z := by
    fun_prop (disch := exact hz.ne')
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ (by simpa using maj.tendsto)
  filter_upwards [hpos] with w hw
  rw [rightResolvent_identity hL hw hz,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right
    (by simpa only [one_div] using rightResolvent_bound hL hw) (norm_nonneg _))) (norm_nonneg _)

/-- Operator-norm complex holomorphy with its precise derivative on the
full resolvent half-plane. -/
theorem rightResolvent_hasDerivAt {L : ℝ} (hL : 0<L) {z : ℂ} (hz : 0<z.re) :
    HasDerivAt (rightResolvent hL) (-(rightResolvent hL z)^2) z := by
  rw [hasDerivAt_iff_tendsto_slope,pow_two]
  have lim : Tendsto (fun w => -(rightResolvent hL w*rightResolvent hL z)) (𝓝[≠] z)
      (𝓝 (-(rightResolvent hL z*rightResolvent hL z))) :=
    (((rightResolvent_continuousAt hL hz).tendsto.mul tendsto_const_nhds).neg).mono_left nhdsWithin_le_nhds
  apply lim.congr'
  have hpos : ∀ᶠ w : ℂ in 𝓝 z, 0<w.re := Complex.continuous_re.continuousAt (Ioi_mem_nhds hz)
  filter_upwards [hpos.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hn
  change _=(w-z)⁻¹ • (rightResolvent hL w-rightResolvent hL z)
  rw [rightResolvent_identity hL hw hz,←neg_sub w z,smul_smul,mul_neg,
    inv_mul_cancel₀ (sub_ne_zero.mpr hn)]
  exact (neg_one_smul ℂ _).symm

private theorem regularized_difference {L : ℝ} (hL : 0<L) {w : ℂ} (hw : 0<w.re) :
    rightResolvent hL w*(1-complexPositiveResolvent hL 1)=complexPositiveResolvent hL 1-
      w • (rightResolvent hL w*complexPositiveResolvent hL 1) := by
  let R := rightResolvent hL w
  let A := complexPositiveResolvent hL 1
  have eq := rightResolvent_identity hL (w := w) (z := 1) hw (by norm_num)
  rw [show rightResolvent hL (1:ℂ)=A by simpa [A] using (rightResolvent_ofReal hL zero_lt_one)] at eq
  change R-A=(1-w) • (R*A) at eq
  change R*(1-A)=A-w • (R*A)
  rw [sub_smul (1:ℂ) w (R*A),one_smul] at eq
  rw [mul_sub R 1 A,mul_one]
  calc
    _ = (R-A)+A-R*A := by abel
    _ = _ := by rw [eq]; abel

/-- The regularized resolvent is bounded at the vertex even when A has
a kernel. At infinity it decays like the inverse radius. The bounds
are uniform for the outer rays and the negative-axis banks. -/
theorem rightResolvent_regularized_exp_bound {L : ℝ} (hL : 0<L) {w : ℂ}
    (hw : Real.cos w.im≤ -(1/2 : ℝ)) :
    ‖rightResolvent hL (-Complex.exp w)*(1-complexPositiveResolvent hL 1)‖≤3 ∧
    ‖rightResolvent hL (-Complex.exp w)*(1-complexPositiveResolvent hL 1)‖≤4/‖Complex.exp w‖ := by
  let z := -Complex.exp w
  let R := rightResolvent hL z
  let A := complexPositiveResolvent hL 1
  have hr : 0<‖Complex.exp w‖ := norm_pos_iff.mpr (Complex.exp_ne_zero w)
  have geom : ‖Complex.exp w‖≤2*z.re := by
    rw [Complex.norm_exp]
    change Real.exp w.re≤2*(-Complex.exp w).re
    rw [Complex.neg_re,Complex.exp_re]
    nlinarith only [mul_le_mul_of_nonneg_left hw (Real.exp_pos w.re).le]
  have hz : 0<z.re := by linarith
  have b : ‖R‖≤2/‖Complex.exp w‖ := (rightResolvent_bound hL hz).trans ((div_le_div_iff₀ hz hr).mpr (by linarith))
  have a : ‖A‖≤1 := by simpa [A] using complexPositive_bound hL zero_lt_one
  have one : ‖(1 : IntervalCL2 L →L[ℂ] IntervalCL2 L)‖≤1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  have j : ‖1-A‖≤2 := (norm_sub_le ..).trans (by linarith)
  change ‖R*(1-A)‖≤3 ∧ ‖R*(1-A)‖≤_
  constructor
  · have eq : R*(1-A)=A-z • (R*A) := regularized_difference hL hz
    rw [eq]
    apply (norm_sub_le ..).trans
    rw [norm_smul,show ‖z‖=‖Complex.exp w‖ from norm_neg _]
    have p : ‖R*A‖≤2/‖Complex.exp w‖ :=
      (norm_mul_le ..).trans (by simpa only [mul_one] using mul_le_mul b a (norm_nonneg _) (by positivity))
    have q := mul_le_mul_of_nonneg_left p hr.le
    rw [mul_div_cancel₀ _ hr.ne'] at q
    linarith
  · apply (norm_mul_le ..).trans
    have h := mul_le_mul b j (norm_nonneg _) (by positivity)
    exact h.trans_eq (by ring)

/-- Separate the scalar regularizing pole before deforming the sector
contour to the two sides of the negative real axis. -/
theorem spectral_regularizer_split {L : ℝ} (hL : 0<L) {z : ℂ} (hz : z.re<0) (hz1 : 1+z≠0) :
    let P := -rightResolvent hL (-z)
    let A := complexPositiveResolvent hL 1
    (z/(1+z)) • P-P*(1-A)=(1/(1+z)) • A := by
  let R := rightResolvent hL (-z)
  let A := complexPositiveResolvent hL 1
  change (z/(1+z)) • (-R)-(-R)*(1-A)=(1/(1+z)) • A
  have d := regularized_difference hL (w := -z) (by simpa using hz)
  change R*(1-A)=A-(-z) • (R*A) at d
  have e : R-A=(1+z) • (R*A) := by
    rw [neg_smul z (R*A),sub_neg_eq_add,mul_sub R 1 A,mul_one] at d
    rw [add_smul (1:ℂ) z (R*A),one_smul]
    calc
      R-A = (R-R*A)-A+R*A := by abel
      _ = _ := by rw [d]; abel
  have ra : (1/(1+z)) • (R-A)=R*A := by rw [e,smul_smul,one_div,inv_mul_cancel₀ hz1,one_smul]
  rw [neg_mul R (1-A),sub_neg_eq_add,smul_neg (z/(1+z)) R,mul_sub R 1 A,mul_one,←ra,smul_sub]
  have split : z/(1+z)+1/(1+z)=1 := by field_simp; ring
  have rk := congrArg (fun c : ℂ => c • R) split
  change (z/(1+z)+1/(1+z)) • R=(1:ℂ) • R at rk
  rw [add_smul (z/(1+z)) (1/(1+z)) R,one_smul] at rk
  calc
    _ = (-((z/(1+z)) • R)+R-(1/(1+z)) • R)+(1/(1+z)) • A := by abel
    _ = (-((z/(1+z)) • R)+((z/(1+z)) • R+(1/(1+z)) • R)-(1/(1+z)) • R)+(1/(1+z)) • A :=
      congrArg (fun v => (-((z/(1+z)) • R)+v-(1/(1+z)) • R)+(1/(1+z)) • A) rk.symm
    _ = _ := by abel

theorem spectral_regularizer_add {L : ℝ} (hL : 0<L) {z : ℂ} (hz : 0<(-z).re) (hz1 : z≠ -1) :
    let Q := -rightResolvent hL (-z)
    let R₁ := complexPositiveResolvent hL 1
    (z/(1+z)) • Q=Q*(1-R₁)+(1+z)⁻¹ • R₁ := by
  have h : 1+z≠0 := by intro e; apply hz1; linear_combination e
  have d := spectral_regularizer_split hL (z := z) (by simpa using hz) h
  simpa only [one_div,add_comm] using sub_eq_iff_eq_add.mp d

/-- Closedness, density of the domain, and single-valuedness of the actual
complex Sobolev graph, including lengths where A has a nontrivial kernel. -/
theorem complex_closed_dense_operator {L : ℝ} (hL : 0<L) :
    IsClosed {p : IntervalCL2 L × IntervalCL2 L | ComplexSobolevKdVGraph L p.1 p.2} ∧
      Dense {x : IntervalCL2 L | ∃ f, ComplexSobolevKdVGraph L x f} ∧
      ∀ x f g, ComplexSobolevKdVGraph L x f → ComplexSobolevKdVGraph L x g → f=g := by
  constructor
  · have e (p : IntervalCL2 L × IntervalCL2 L) : ComplexSobolevKdVGraph L p.1 p.2 ↔
        p.1=complexPositiveResolvent hL 1 (p.1+p.2) := by
      rw [←complexOperatorGraph_iff_sobolev hL,complexPositive_graph hL zero_lt_one,one_smul]
    simp_rw [e]
    exact isClosed_eq continuous_fst ((complexPositiveResolvent hL 1).continuous.comp (continuous_fst.add continuous_snd))
  constructor
  · intro x
    apply mem_closure_of_tendsto (scaledShift_power_limit hL 1 x)
    apply Filter.Eventually.of_forall
    intro n
    obtain ⟨_,f,hg,_⟩ := scaledShift_range hL n 1 x
    exact ⟨f,(complexOperatorGraph_iff_sobolev hL _ _).mp hg⟩
  · intro x f g hf hg
    exact complexGraph_singleValued hL ((complexOperatorGraph_iff_sobolev hL _ _).mpr hf)
      ((complexOperatorGraph_iff_sobolev hL _ _).mpr hg)

/-- For the spectral variable λ of A, every point outside the sector with
half-angle θ has an actual resolvent (λ−A)⁻¹, uniformly after multiplying by
λ. The constant is 1/(-cos θ) for π/2<θ≤π. -/
theorem complex_sectorial_bound {L : ℝ} (hL : 0<L) {θ : ℝ}
    (hθ : Real.pi/2<θ) (hπ : θ≤Real.pi) {z : ℂ} (hz : z≠0) (hout : θ≤|z.arg|) :
    ∃ B : IntervalCL2 L →L[ℂ] IntervalCL2 L, ‖z • B‖ ≤ 1/(-Real.cos θ) ∧
      ∀ b x, ComplexSobolevKdVGraph L x (z • x-b) ↔ x=B b := by
  have hc : 0 < -Real.cos θ :=
    neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt hθ (by linarith [Real.pi_pos]))
  have e := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos] : 0≤θ) (Complex.abs_arg_le_pi z) hout
  rw [Real.cos_abs] at e
  have geom : ‖z‖*(-Real.cos θ)≤(-z).re := by
    rw [Complex.neg_re,←Complex.norm_mul_cos_arg z]; nlinarith only [mul_le_mul_of_nonneg_left e (norm_nonneg z)]
  have hp : 0<(-z).re := (mul_pos (norm_pos_iff.mpr hz) hc).trans_le geom
  obtain ⟨R,hR,eq⟩ := complex_right_resolvent hL hp
  refine ⟨-R,?_,?_⟩
  · rw [norm_smul,norm_neg]
    calc
      _ ≤ ‖z‖*(1/(-z).re) := mul_le_mul_of_nonneg_left hR (norm_nonneg z)
      _ ≤ _ := by rw [mul_one_div,div_le_div_iff₀ hp hc,one_mul]; exact geom
  · intro b x
    simpa only [neg_smul,sub_neg_eq_add,map_neg,neg_apply,sub_eq_add_neg,neg_neg,add_comm] using eq (-b) x

end KdVFull.Endpoints
