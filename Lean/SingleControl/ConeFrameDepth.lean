module
public import SingleControl.ConeFrameOrbit

/-! # Sign of the wall defining function throughout a normal strip -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
set_option maxHeartbeats 600000


variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {w : WallMotion dom} {L : ℝ} {f : Frame L}

theorem WallOrbit.point (r : WallOrbit w f) (s : ℝ) : f.point s ∈ frontier Ω := by
  rw [r.wall]
  exact mem_range_self _

private def rate (w : WallMotion dom) (f : Frame L) (s d : ℝ) :=
  fderiv ℝ w.ψ (f.chart s d) (-f.n s)

private theorem rate_wall (r : WallOrbit w f) (s : ℝ) : rate w f s 0 = -1 := by
  rw [rate,f.at_wall,map_neg,← Planar.WallData.gradient_pair,r.normal,
    real_inner_self_eq_norm_sq,w.normal (r.point s),one_pow]

private theorem rate_deriv (w : WallMotion dom) (f : Frame L) (s d : ℝ) :
    HasDerivAt (w.ψ ∘ f.chart s) (rate w f s d) d :=
  (w.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt d (f.dd s d)

private theorem uniform_depth (r : WallOrbit w f) :
    ∃ R > 0, ∀ s d : ℝ, |d| ≤ R → 0 < f.J s d ∧ rate w f s d < 0 := by
  have hr : Continuous (fun x : Plane => rate w f x.2 x.1) :=
    ((w.smooth.continuous_fderiv (by simp)).comp (f.cmap.comp
      (continuous_snd.prodMk continuous_fst))).clm_apply (f.cn.comp continuous_snd).neg
  have hJ : Continuous (fun x : Plane => f.J x.2 x.1) :=
    continuous_const.sub ((f.ck.comp continuous_snd).mul continuous_fst)
  have hn : ∀ᶠ d in 𝓝 (0:ℝ), ∀ s ∈ Icc 0 L, 0 < f.J s d ∧ rate w f s d < 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s _
    have h₁ : 0 < f.J s 0 := by simp [Frame.J]
    have h₂ : rate w f s 0 < 0 := by rw [rate_wall r]; simp
    exact ((hJ.tendsto (0,s)).eventually (lt_mem_nhds h₁)).and
      ((hr.tendsto (0,s)).eventually (gt_mem_nhds h₂))
  obtain ⟨R,hR,hq⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨R/2,half_pos hR,?_⟩
  intro s d hd
  have h₀ := hq (show dist d 0 < R by rw [Real.dist_eq,sub_zero]; linarith)
  have h₁ : Function.Periodic (fun t => f.J t d) L := fun _ => f.add_period_J _ _
  have h₂ : Function.Periodic (fun t => rate w f t d) L := by
    intro t
    simp only [rate,f.add_period,f.periodN t]
  have h₃ := h₁.zsmul (toIcoDiv f.length 0 s) (toIcoMod f.length 0 s)
  have h₄ := h₂.zsmul (toIcoDiv f.length 0 s) (toIcoMod f.length 0 s)
  rw [toIcoMod_add_toIcoDiv_zsmul] at h₃ h₄
  rw [h₃,h₄]
  exact h₀ _ (Ico_subset_Icc_self (toIcoMod_mem_Ico' f.length s))

/-- Signed normal distances of small absolute value are in the fluid
precisely for strictly positive depths. -/
structure RegularDepth (w : WallMotion dom) (f : Frame L) (R : ℝ) : Prop where
  positive : 0 < R
  jac : ∀ s d : ℝ, |d| ≤ R → 0 < f.J s d
  side : ∀ s d : ℝ, |d| ≤ R → (f.chart s d ∈ Ω ↔ 0 < d)

theorem WallOrbit.regular (r : WallOrbit w f) : ∃ R, RegularDepth w f R := by
  obtain ⟨R,hR,he⟩ := uniform_depth r
  refine ⟨R,hR,fun s d hd => (he s d hd).1,?_⟩
  intro s d hd
  have hd' : d ∈ Icc (-R) R := abs_le.mp hd
  have h₀ : (0:ℝ) ∈ Icc (-R) R := ⟨neg_nonpos.mpr hR.le,hR.le⟩
  have hanti : StrictAntiOn (w.ψ ∘ f.chart s) (Icc (-R) R) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr fun d => (rate_deriv w f s d).continuousAt).continuousOn
    · intro t ht
      rw [(rate_deriv w f s t).deriv]
      exact (he s t (abs_le.mpr (show t ∈ Icc (-R) R from interior_subset ht))).2
  have hz : (w.ψ ∘ f.chart s) 0 = 0 := by
    rw [Function.comp_apply,f.at_wall,(w.wall _ (r.point s)).1]
  rw [w.region]
  exact (show w.ψ (f.chart s d) < 0 ↔ 0 < d by
    simpa only [hz] using!
      hanti.lt_iff_gt hd' h₀)

/-- No boundary point is interior to the closure, by the nonzero
gradient in the wall defining function. -/
theorem regular_open (w : WallMotion dom) : interior (closure Ω) = Ω := by
  refine Subset.antisymm ?_ (dom.isOpen.subset_interior_iff.mpr subset_closure)
  intro x hx
  by_contra hn
  have hw : x ∈ frontier Ω := ⟨interior_subset hx,fun hi => hn (interior_subset hi)⟩
  have hle : closure Ω ⊆ {y | w.ψ y ≤ 0} :=
    closure_minimal (fun y hy => ((w.region y).mp hy).le)
      (isClosed_le w.smooth.continuous continuous_const)
  have hmax : IsLocalMax w.ψ x := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    rw [(w.wall x hw).1]
    exact hle hy
  exact norm_ne_zero_iff.mp ((w.normal hw).trans_ne one_ne_zero)
    (by simp [Spatial.gradient,hmax.fderiv_eq_zero])

end SingleControl.Cone.Rough
