module
public import KdVFull.Spectrum.ObservationReflection

@[expose] public section
noncomputable section
open Set MeasureTheory intervalIntegral KdV
open scoped RealInnerProductSpace
namespace KdVFull.Spectrum

/-- Green duality on the physical closed cylinder. The left boundary slope
vanishes on the adjoint field, and the right slope pairs with the control. -/
theorem classical_boundary_duality {L T : ℝ} (_hL : 0 < L) (hT : 0 < T)
    (Y Z : Moment.ClassicalField L) (cY : Continuous (Function.uncurry Y.dx)) (cZ : Continuous (Function.uncurry Z.dx))
    (by' : ∀ t ∈ Icc 0 T, Y.val t 0=0 ∧ Y.val t L=0)
    (bz : ∀ t ∈ Icc 0 T, Z.val t 0=0 ∧ Z.val t L=0 ∧ Z.dx t 0=0)
    (ey : ∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, Y.dt t x+Y.dx t x+Y.dxxx t x=0)
    (ez : ∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, Z.dt t x+Z.dx t x+Z.dxxx t x=0) :
    (∫ x in (0:ℝ)..L, Y.val T x*Z.val T x)-(∫ x in (0:ℝ)..L, Y.val 0 x*Z.val 0 x)=
      ∫ s in (0:ℝ)..T, Y.dx s L*Z.dx s L := by
  let dens := fun t x => Y.val t x*Z.val t x
  let rate := fun t x => Y.dt t x*Z.val t x+Y.val t x*Z.dt t x
  have cd (t : ℝ) : Continuous (dens t) := (Y.cont.mul Z.cont).comp (continuous_const.prodMk continuous_id)
  have cr : Continuous (Function.uncurry rate) := (Y.contT.mul Z.cont).add (Y.cont.mul Z.contT)
  have dr (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun s => ∫ x in (0:ℝ)..L, dens s x) (Y.dx t L*Z.dx t L) t := by
    have D := Moment.integral_time_derivative 0 L t dens rate cd cr (fun x hx s => (Y.time s x hx).mul (Z.time s x hx))
    have ci : Continuous (fun x => (Y.dx t x+Y.dxxx t x)*Z.val t x+Y.val t x*(Z.dx t x+Z.dxxx t x)) :=
      (((Y.contX t).add (Y.contXXX t)).mul (Z.cont.comp (continuous_const.prodMk continuous_id))).add
        ((Y.cont.comp (continuous_const.prodMk continuous_id)).mul ((Z.contX t).add (Z.contXXX t)))
    have G := Moment.airy_green_integral (a := 0) (b := L) (fun x hx => ⟨(Y.space t x hx).1,
      (Y.space t x hx).2.1,(Y.space t x hx).2.2,(Z.space t x hx).1,(Z.space t x hx).2.1,(Z.space t x hx).2.2⟩)
      (ci.intervalIntegrable 0 L)
    have rEq : (∫ x in (0:ℝ)..L, rate t x) =
        -(∫ x in (0:ℝ)..L, (Y.dx t x+Y.dxxx t x)*Z.val t x+Y.val t x*(Z.dx t x+Z.dxxx t x)) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp [rate]
      linear_combination Z.val t x*(ey t ht x hx)+Y.val t x*(ez t ht x hx)
    rw [rEq,G] at D
    obtain ⟨y0,yL⟩ := by' t ht
    obtain ⟨z0,zL,zp⟩ := bz t ht
    simpa only [Moment.greenFlux,y0,yL,z0,zL,zp,mul_zero,zero_mul,add_zero,sub_zero,zero_sub,neg_neg] using D
  have cb := (cY.mul cZ).comp (continuous_id.prodMk (continuous_const (y := L)))
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => dr s (uIcc_of_le hT.le ▸ hs))
    (cb.intervalIntegrable 0 T)).symm

theorem physical_inner {L : ℝ} (hL : 0 < L) {a b : IntervalL2 L} {f g : ℝ → ℝ}
    (ha : ⇑a =ᵐ[intervalMeasure L] f) (hb : ⇑b =ᵐ[intervalMeasure L] g) :
    ⟪a,b⟫=∫ x in (0:ℝ)..L, f x*g x := by
  rw [L2.inner_def,intervalIntegral.integral_of_le hL.le,integral_Ioc_eq_integral_Ioo]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ha,hb] with t ht hu
  simp [ht,hu,mul_comm]

theorem control_test_field {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (g : SmoothInput T) :
    ∃ Y : Moment.ClassicalField L, Continuous (Function.uncurry Y.dx) ∧
      ⇑(0 : IntervalL2 L) =ᵐ[intervalMeasure L] Y.val 0 ∧
      ⇑(terminalControl hL hT (testState g)) =ᵐ[intervalMeasure L] Y.val T ∧
      (∀ t ∈ Icc 0 T, Y.val t 0=0 ∧ Y.val t L=0 ∧ Y.dx t L=g t) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, Y.dt t x+Y.dx t x+Y.dxxx t x=0) := by
  let R := Linear.positiveFamily hL
  let D := boundarySourceData (L := L) g
  obtain ⟨W,cW,rW,bW,eW⟩ := Linear.classicalField_exists hL hT R (R.boundaryCorrection hL hT.le g)
    D.field D.cont D.represents D.time D.contRate
  let Y := addNeumannLift g W
  obtain ⟨cY,eY,bY,iY⟩ := addNeumannLift_recovers hL g W cW eW bW
  have h₀ : ⇑(0 : IntervalL2 L) =ᵐ[intervalMeasure L] Y.val 0 := by
    rw [show Y.val 0=W.val 0 from iY]
    have he := rW 0 ⟨le_rfl,hT.le⟩
    change ⇑((R.boundaryCorrection hL hT.le g).val 0) =ᵐ[intervalMeasure L] W.val 0 at he
    simpa only [R.boundaryCorrection_initial] using he
  let y := fieldState hL.le Y.val Y.cont
  have cv := fieldState_continuous hL.le Y.val Y.cont
  have rep := fieldState_ae hL.le Y.val Y.cont
  have hw := classical_forcedWeak hL hT Y cY (fun _ _ => 0) eY (fun t h => ⟨(bY t h).1,(bY t h).2.1⟩)
    0 (testState g) 0 y h₀ (by
      filter_upwards [(smooth_memLp g).coeFn_toLp,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hm
      exact ht.trans (bY t (Ioo_subset_Icc_self hm)).2.2.symm) (by
      filter_upwards [Lp.coeFn_zero (IntervalL2 L) 1 (intervalMeasure T)] with t ht
      change (0 : KdVForcing L T) t=0 at ht
      rw [ht]; exact Lp.coeFn_zero ..) (fun t _ => rep t)
  refine ⟨Y,cY,h₀,?_,bY,eY⟩
  rw [terminalControl_eq_of_weak hL hT (testState g) cv.continuousOn hw]
  exact rep T

/-- On smooth terminal states, the Hilbert observation is the physical
right Neumann trace of the backward homogeneous adjoint solution. -/
theorem observed_classical {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (Z : Moment.ClassicalField L) (cZ : Continuous (Function.uncurry Z.dx)) (x : IntervalL2 L)
    (rx : ⇑x =ᵐ[intervalMeasure L] Z.val T)
    (bz : ∀ t ∈ Icc 0 T, Z.val t 0=0 ∧ Z.val t L=0 ∧ Z.dx t 0=0)
    (ez : ∀ t ∈ Icc 0 T, ∀ s ∈ uIcc 0 L, Z.dt t s+Z.dx t s+Z.dxxx t s=0) :
    ⇑(boundaryObservation hL hT x) =ᵐ[intervalMeasure T] fun t => Z.dx t L := by
  let trace := fun t => Z.dx t L
  have ct : Continuous trace := cZ.comp (continuous_id.prodMk continuous_const)
  have ht := continuousOn_interval_memLp (L := T) ct.continuousOn
  let v := ht.toLp trace
  have e : boundaryObservation hL hT x=v := by
    apply (smoothControls_dense T).eq_of_inner_right ℝ
    rintro u ⟨g,hu⟩
    have eu : u=testState g := Lp.ext (hu.trans (smooth_memLp g).coeFn_toLp.symm)
    subst u
    obtain ⟨Y,cY,y₀,yT,bY,eY⟩ := control_test_field hL hT g
    have G := classical_boundary_duality hL hT Y Z cY cZ (fun t h => ⟨(bY t h).1,(bY t h).2.1⟩) bz eY ez
    have I := physical_inner hL y₀ (fieldState_ae hL.le Z.val Z.cont 0)
    simp only [inner_zero_left] at I
    rw [←I,sub_zero] at G
    rw [←terminal_duality,physical_inner hL yT rx,physical_inner hT (smooth_memLp g).coeFn_toLp ht.coeFn_toLp,G]
    apply intervalIntegral.integral_congr
    intro t hm
    change Y.dx t L*Z.dx t L=g t*Z.dx t L
    rw [(bY t (uIcc_of_le hT.le ▸ hm)).2.2]
  rw [e]
  exact ht.coeFn_toLp

theorem observed_reflected_field {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (Y : Moment.ClassicalField L) (cY : Continuous (Function.uncurry Y.dx))
    (x : IntervalL2 L) (rx : ⇑x =ᵐ[intervalMeasure L] Y.val 0)
    (by' : ∀ t ∈ Icc 0 T, Y.val t 0=0 ∧ Y.val t L=0 ∧ Y.dx t L=0)
    (ey : ∀ t ∈ Icc 0 T, ∀ s ∈ uIcc 0 L, Y.dt t s+Y.dx t s+Y.dxxx t s=0) :
    ⇑(boundaryObservation hL hT (reflectState L x)) =ᵐ[intervalMeasure T] fun t => -Y.dx (T-t) 0 := by
  let Z := reflectField hL T Y
  have rz : ⇑(reflectState L x) =ᵐ[intervalMeasure L] Z.val T := by
    filter_upwards [reflectState_ae x,(reflection_preserves L).quasiMeasurePreserving.ae rx] with s hs he
    simpa [Z,reflectField] using hs.trans he
  have res := observed_classical hL hT Z
    ((cY.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).neg)
    (reflectState L x) rz (by
      intro t ht
      obtain ⟨a,b,c⟩ := by' (T-t) (reflect_mem ht)
      simp [Z,reflectField,a,b,c]) (by
      intro t ht s hs
      have e := ey (T-t) (reflect_mem ht) (L-s) (uIcc_of_le hL.le ▸ reflect_mem (uIcc_of_le hL.le ▸ hs))
      dsimp [Z,reflectField]
      linarith)
  simpa [Z,reflectField] using res

end KdVFull.Spectrum
