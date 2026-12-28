module
public import SingleControl.ConePointwise

/-! # Orientation and registration of the full-period chart and the inlet -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
set_option maxHeartbeats 600000

variable {L δ : ℝ} {f : Frame L} {A E Γ : Set Plane} {c : Arcs (interior A) Γ}
  {dom : Domain (interior A) Γ}

private lemma units {x : Plane} {g : Vec} (hx : x.1 ^ 2 + x.2 ^ 2 = 1)
    (hg : ‖g‖ = 1) (h : ⟪vector (rotate x),g⟫_ℝ = 0)
    (hs : 0 ≤ ⟪vector x,g⟫_ℝ) : vector x = g := by
  have hg' : ⟪g,g⟫_ℝ = (1:ℝ) := by rw [real_inner_self_eq_norm_sq,hg,one_pow]
  have hq : ⟪vector x,g⟫_ℝ ^ 2 + ⟪vector (rotate x),g⟫_ℝ ^ 2 =
      (x.1 ^ 2 + x.2 ^ 2) * ⟪g,g⟫_ℝ := by
    simp only [PiLp.inner_apply]
    simp [Fin.sum_univ_two,vector,rotate]
    ring
  rw [hx,h,hg'] at hq
  have he : ⟪vector x,g⟫_ℝ = 1 := by nlinarith
  have hv : ‖vector x‖ ^ 2 = (1:ℝ) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply]
    simpa [Fin.sum_univ_two,vector,pow_two] using hx
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hsq := norm_sub_sq_real (vector x) g
  nlinarith

private theorem point_wall (tube : Tube f A E δ) (s : ℝ) :
    f.point s ∈ frontier (interior A) := by
  rw [tube.wall_interior,tube.wall]
  exact mem_range_self _

/-- The tubular chart's normal agrees with the normalized wall gradient.
The sign uses that small positive depths belong to the fluid. -/
theorem frame_normal (tube : Tube f A E δ) (w : WallMotion dom) (s : ℝ) :
    vector (f.n s) = gradient w.ψ (f.point s) := by
  have hw (t : ℝ) := (w.wall _ (point_wall tube t)).1
  apply units (f.unit s) (w.normal (point_wall tube s))
  · rw [Planar.WallData.gradient_pair]
    have hd := (w.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (f.dpoint s)
    exact hd.unique ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall hw))
  rw [Planar.WallData.gradient_pair,← neg_nonpos,← map_neg,← f.at_wall s]
  have hd := (w.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 (f.dd s 0)
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT (show 0 < 2*δ by linarith [tube.depth])] with d hd
  simp only [Function.comp_apply,zero_add,f.at_wall,hw,sub_zero,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hd.1.le)
    ((w.region _).mp (tube.inner s d ⟨hd.1,hd.2.le⟩)).le

def AlignedFrame (f : Frame L) (c : Arcs (interior A) Γ) (θ : ℝ) : Prop :=
  c.L < L ∧ ∀ s ∈ Icc 0 c.L, f.point (θ+s) = c.ξ s ∧ vector (f.n (θ+s)) = c.n s

/-- The two arclength parameters on the inlet differ by translation. -/
theorem align_frame (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    (c : Arcs (interior A) Γ) : ∃ θ : ℝ, AlignedFrame f c θ := by
  obtain ⟨w⟩ := WallMotion.exists_motion h
  have hz : 0 ∈ Icc 0 c.L ∪ Icc c.d c.e := Or.inl (left_mem_Icc.mpr c.pos.le)
  have hw := c.frontier_mem h hz
  rw [tube.wall_interior,tube.wall] at hw
  obtain ⟨θ,hθ⟩ := hw
  obtain ⟨R,hR⟩ := h.bounded.closure.subset_closedBall (0 : Plane)
  obtain ⟨K,hK⟩ := w.flow.smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Plane) R) (isCompact_closedBall _ _)
  let γ := fun t => f.point (θ+t)
  have he : EqOn γ (w.path (c.ξ 0)) (Icc 0 c.L) := by
    refine ODE_solution_unique_of_mem_Icc_right
      (v := fun _ => w.flow.Z) (s := fun _ => Metric.closedBall 0 R)
      (fun _ _ => hK) (f.cp.comp (continuous_const.add continuous_id)).continuousOn ?_ ?_
      (w.path_smooth _).continuous.continuousOn (fun t _ => (w.curve _ t).hasDerivWithinAt) ?_ ?_
    · intro t _
      have hd : HasDerivAt γ (rotate (f.n (θ+t))) t := by
        simpa [γ,Function.comp_def] using (f.dpoint (θ+t)).scomp t ((hasDerivAt_id' t).const_add θ)
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      apply vectorEquiv.injective
      simp only [γ,vectorEquiv_apply,w.vector_field (point_wall tube _),← frame_normal tube w]
      ext i
      fin_cases i <;> simp [rotate,vector]
    · exact fun t _ => hR (point_wall tube _).1
    · exact fun t _ => hR (w.on_wall (c.frontier_mem h hz) t).1
    · simp [γ,hθ]
  have he' {t : ℝ} (ht : t ∈ Icc 0 c.L) : f.point (θ+t) = c.ξ t :=
    (he ht).trans (w.inlet_curve c ht)
  refine ⟨θ,?_,fun t ht => ⟨he' ht,?_⟩⟩
  · by_contra! heq
    have hL : L ∈ Icc 0 c.L := ⟨f.length.le,heq⟩
    exact f.length.ne' (c.inj (Or.inl hL) hz ((he' hL).symm.trans ((f.period θ).trans hθ)))
  · rw [frame_normal tube w,he' ht,w.prescribed_normal c (Or.inl ht)]

end SingleControl.Cone.Rough
