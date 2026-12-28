module

public import Planar.ArcProof.WallFlow

/-!
# The arclength orbit of a connected wall

The tangential projection has a local inverse. Thus any two nearby wall
points are related by a short flow time. Connectedness propagates the
relation globally, and compactness gives a strictly positive travel time.
-/

@[expose] public noncomputable section
namespace Planar.ArcControl.WallMotion
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} (w : WallMotion dom)

/-- Local time along the wall, also defined in an ambient
neighbourhood. The inverse identities are needed in both directions. -/
theorem coordinate {x : Plane} (hx : x ∈ frontier Ω) :
    ∃ k : Plane → ℝ, k x = 0 ∧ (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ k z) ∧
      (∀ᶠ z in 𝓝 x, z ∈ frontier Ω → w.path x (k z) = z) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), k (w.path x t) = t := by
  have hn : gradient w.ψ x ≠ 0 := norm_ne_zero_iff.mp ((w.normal hx).trans_ne one_ne_zero)
  let l := Arc.projection (gradient w.ψ x)
  let F := fun z => (w.ψ z, l z)
  have hF : ContDiff ℝ ∞ F := w.smooth.prodMk l.contDiff
  let A := (fderiv ℝ F x).toContinuousLinearEquivOfDetNeZero
    (Arc.coordinate_invertible w.smooth hn)
  have hd : HasFDerivAt F (A : Plane →L[ℝ] Plane) x := by
    rw [show (A : Plane →L[ℝ] Plane) = fderiv ℝ F x from
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _]
    exact (hF.differentiable (by simp) _).hasFDerivAt
  let g := l ∘ w.path x
  have hg : ContDiffAt ℝ ∞ g 0 := (l.contDiff.comp (w.path_smooth x)).contDiffAt
  have hu : HasDerivAt g (l (w.flow.Z x)) 0 := by
    simpa only [w.path_zero] using l.hasFDerivAt.comp_hasDerivAt 0 (w.curve x 0)
  have hp : l (w.flow.Z x) ≠ 0 := by
    rw [w.flow.agree _ hx.1]
    apply ne_of_gt
    simpa [l, Arc.projection, Transit.dot, Extension.field, Arc.detFactor, add_comm] using
      Arc.detFactor_pos hn
  have hnz : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have he := hu.hasFDerivAt_equiv hp
  let a := hg.localInverse he hnz
  have ha : ContDiffAt ℝ ∞ a (g 0) := hg.to_localInverse he hnz
  have hai : ∀ᶠ s in 𝓝 (g 0), g (a s) = s :=
    (hg.hasStrictFDerivAt' he hnz).eventually_right_inverse
  have hg0 : g 0 = l x := by simp [g]
  have hal : a (g 0) = 0 := hg.localInverse_apply_image he hnz
  let k := a ∘ l
  have hl : Tendsto l (𝓝 x) (𝓝 (g 0)) := by rw [hg0]; exact l.continuous.continuousAt
  have hk : Tendsto k (𝓝 x) (𝓝 0) := by
    simpa only [hal] using ha.continuousAt.tendsto.comp hl
  have hc : Tendsto (w.path x ∘ k) (𝓝 x) (𝓝 x) := by
    simpa only [w.path_zero] using ((w.path_smooth x).continuous.tendsto 0).comp hk
  let b := hF.contDiffAt.localInverse hd hnz
  have hb : ∀ᶠ z in 𝓝 x, b (F z) = z := (hF.contDiffAt.hasStrictFDerivAt' hd hnz).eventually_left_inverse
  have hk₀ : k x = 0 := by change a (l x) = 0; rw [← hg0,hal]
  refine ⟨k,hk₀,?_,?_,(hg.hasStrictFDerivAt' he hnz).eventually_left_inverse⟩
  · let e := hg.toOpenPartialHomeomorph g he hnz
    have hg' : ContDiff ℝ ∞ g := l.contDiff.comp (w.path_smooth x)
    have hd₀ : deriv g 0 ≠ 0 := hu.deriv.trans_ne hp
    have hd' := (hg'.continuous_deriv (by simp)).continuousAt (x := 0)
    have hn' : ∀ᶠ t in 𝓝 (0:ℝ), deriv g t ≠ 0 := hd'.eventually_ne hd₀
    have ht : e.target ∈ 𝓝 (g 0) :=
      e.open_target.mem_nhds (hg.image_mem_toOpenPartialHomeomorph_target he hnz)
    filter_upwards [hl.eventually (show ∀ᶠ t in 𝓝 (g 0), t ∈ e.target from ht),
      hk.eventually hn'] with z hz hdg
    have ha' : ContDiffAt ℝ ∞ a (l z) :=
      e.contDiffAt_symm_deriv hdg hz ((hg'.differentiable (by simp) _).hasDerivAt)
        hg'.contDiffAt
    exact ha'.comp z l.contDiff.contDiffAt
  · filter_upwards [hl.eventually hai,hc.eventually hb,hb] with z hz hw hb'
    intro hzw
    have hf : F (w.path x (k z)) = F z :=
      Prod.ext ((w.wall _ (w.on_wall hx _)).1.trans (w.wall _ hzw).1.symm) hz
    exact hw.symm.trans ((congrArg b hf).trans hb')

theorem near {x : Plane} (hx : x ∈ frontier Ω) :
    ∀ᶠ y in 𝓝[frontier Ω] x, ∃ t : ℝ, t < 1 ∧ w.path x t = y := by
  obtain ⟨k,hk,hc,he,_⟩ := w.coordinate hx
  have ht : Tendsto k (𝓝 x) (𝓝 0) := hk ▸ hc.self_of_nhds.continuousAt.tendsto
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    (ht.eventually (gt_mem_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds]
    with y h hy hty
  exact ⟨k y,hty,h hy⟩

/-- Every pair of points of a connected wall lies on the same orbit. -/
theorem transitive (hc : IsPreconnected (frontier Ω)) {x y : Plane}
    (hx : x ∈ frontier Ω) (hy : y ∈ frontier Ω) : ∃ t, w.path x t = y := by
  refine hc.induction₂ (fun a b => ∃ t, w.path a t = b) ?_ ?_ ?_ hx hy
  · intro z hz
    filter_upwards [w.near hz] with a ha
    obtain ⟨t,_,ht⟩ := ha
    exact ⟨t,ht⟩
  · rintro a b c _ _ _ ⟨s,rfl⟩ ⟨t,rfl⟩
    exact ⟨t+s,w.path_add a t s⟩
  · rintro a b _ _ ⟨s,rfl⟩
    exact ⟨-s,by rw [← w.path_add, neg_add_cancel, w.path_zero]⟩

/-- Accumulation of integer-time samples supplies arbitrarily late visits
after a bounded local adjustment. This avoids any choice of a period. -/
theorem reaches_after (hc : IsPreconnected (frontier Ω)) {x y : Plane}
    (hx : x ∈ frontier Ω) (hy : y ∈ frontier Ω) (B : ℝ) :
    ∃ t, B < t ∧ w.path x t = y := by
  have hk := dom.bounded.isCompact_closure.of_isClosed_subset
    isClosed_frontier (frontier_subset_closure (s := Ω))
  obtain ⟨z,hz,φ,hφ,hlim⟩ := hk.tendsto_subseq
    (x := fun n : ℕ => w.path x n) (fun _ => w.on_wall hx _)
  obtain ⟨r,hr⟩ := w.transitive hc hz hy
  have hlim' : Tendsto (fun n => w.path x (φ n)) atTop (𝓝[frontier Ω] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n => w.on_wall hx (φ n)⟩
  have hbig : Tendsto (fun n => (φ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  obtain ⟨n,⟨s,hs,he⟩,hn⟩ :=
    ((hlim'.eventually (w.near hz)).and (hbig.eventually (eventually_gt_atTop (B+1-r)))).exists
  change w.path z s = w.path x (φ n) at he
  change B+1-r < (φ n : ℝ) at hn
  refine ⟨r-s+(φ n : ℝ),by linarith,?_⟩
  rw [w.path_add,← he,← w.path_add,sub_add_cancel,hr]

end Planar.ArcControl.WallMotion
