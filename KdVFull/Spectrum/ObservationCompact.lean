module
public import KdVFull.Spectrum.ObservationSmoothing

@[expose] public section
noncomputable section
open Set Filter Metric KdV
open scoped Topology
namespace KdVFull.Spectrum

theorem forward_joint_continuous {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T) :
    Continuous (fun p : Icc (0:ℝ) T × IntervalL2 L => forward L hL p.1 p.2) := by
  let R := Linear.positiveFamily hL
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ep := half_pos hε
  have hx := Metric.tendsto_nhds.mp (continuous_snd.continuousAt (x := p)) (ε/2) ep
  have ct := continuousOn_iff_continuous_domRestrict.mp (R.homogeneous_continuous hL hT p.2)
  have hs := Metric.tendsto_nhds.mp ((ct.comp continuous_fst).continuousAt (x := p)) (ε/2) ep
  filter_upwards [hx,hs] with q hq hr
  have c : dist (forward L hL q.1 q.2) (forward L hL q.1 p.2) ≤ dist q.2 p.2 := by
    let S := R.solutionOperator hL q.1.property.1
    change dist (S q.2) (S p.2) ≤ dist q.2 p.2
    rw [dist_eq_norm_sub,dist_eq_norm_sub,←map_sub]
    exact R.homogeneous_contraction hL q.1.property.1 _
  change dist (forward L hL q.1 p.2) (forward L hL p.1 p.2)<ε/2 at hr
  exact (dist_triangle _ (forward L hL q.1 p.2) _).trans_lt (by linarith)

/-- Every positive-time homogeneous KdV solution operator is compact on
L². Interval smoothing and the semigroup law transport a bounded H¹ slice
into a compact set independent of the initial datum. -/
theorem forward_compact {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    IsCompactOperator ((Linear.positiveFamily hL).solutionOperator hL hT.le) := by
  let R := Linear.positiveFamily hL
  obtain ⟨B,_,bound⟩ := bounded_slice hL hT
  have hp : IsCompactOperator (primitiveCLM hL.le) :=
    (Static.primitiveProfileCompact hL.le).clm_comp (profileToLp hL.le)
  obtain ⟨K,cK,hK⟩ := hp.image_closedBall_subset_compact B
  let F := fun p : Icc (0:ℝ) T × IntervalL2 L => forward L hL p.1 p.2
  apply (isCompactOperator_iff_image_closedBall_subset_compact (R.solutionOperator hL hT.le).toLinearMap
    (r := 1) zero_lt_one).mpr
  refine ⟨F '' (univ ×ˢ K),(isCompact_univ.prod cK).image (forward_joint_continuous hL hT.le),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨t,ht,v,hv,he⟩ := bound x (mem_closedBall_zero_iff.mp hx)
  refine ⟨(⟨T-t,reflect_mem ht⟩,primitiveCLM hL.le v),⟨mem_univ _,hK ⟨v,mem_closedBall_zero_iff.mpr hv,rfl⟩⟩,?_⟩
  change R.homogeneous (T-t) (primitiveCLM hL.le v)=R.homogeneous T x
  rw [←he,←R.homogeneous_add_time hL (sub_nonneg.mpr ht.2) ht.1,sub_add_cancel]

end KdVFull.Spectrum
