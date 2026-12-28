module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.WallTrace
public import FlowAnalysis.ScalarConvolution

/-!
# Continuation of the weakly harmonic dual field

For the trace component of the harmonic representation, convolving with any sufficiently
small smooth test gives a harmonic function. Its analyticity propagates
local vanishing across an overlapping ball. Varying the test then gives
almost everywhere vanishing, without a pointwise choice of representative.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory Metric LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis.PlanarHarmonic FlowAnalysis.ScalarConvolution
open scoped Topology ContDiff

variable {Ω D : Set Plane}

/-- Distributional harmonicity tested on compactly supported potentials. -/
def WeakHarmonic (Ω : Set Plane) (h : Plane → ℝ) : Prop :=
  ∀ v : Plane → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
    (∫ y, h y * coordinateLaplacian v y) = 0

private theorem reflect_support {g : Plane → ℝ} (a : Plane) :
    tsupport (fun q => g (a - q)) ⊆ (fun q => a - q) ⁻¹' tsupport g :=
  closure_minimal (fun _ h => subset_tsupport g h)
    ((isClosed_tsupport g).preimage (continuous_const.sub continuous_id))

theorem WeakHarmonic.local_convolution {h : Plane → ℝ} (hh : WeakHarmonic Ω h)
    (hi : LocallyIntegrable h) {a : Plane} {r δ : ℝ} (hδ : δ ≤ r)
    (hu : ball a (2*r) ⊆ Ω) {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ ball 0 δ) :
    AnalyticOnNhd ℝ (convolve h g) (ball a r) := by
  apply analyticOnNhd_of_coordinateLaplacian_zero isOpen_ball
    ((convolve_contDiff hi hg hc).of_le (by simp)).contDiffOn
  intro p hp
  rw [coordinateLaplacian_convolve hi hg hc]
  have hsub : tsupport (fun y => g (p-y)) ⊆ Ω := by
    intro y hy
    have hd : p-y ∈ ball 0 δ := hs (reflect_support p hy)
    rw [mem_ball,dist_zero_right,← dist_eq_norm,dist_comm] at hd
    apply hu
    rw [mem_ball] at hp ⊢
    linarith [dist_triangle y p a]
  have h0 := hh (fun y => g (p-y)) (hg.comp (contDiff_const.sub contDiff_id))
    (hc.comp_homeomorph (Homeomorph.subLeft p)) hsub
  simp_rw [coordinateLaplacian_reflected hg] at h0
  exact h0

private theorem continue_ball {h : Plane → ℝ} (hh : WeakHarmonic Ω h)
    (hi : LocallyIntegrable h) {a b : Plane} {r δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ r)
    (hu : ball a (2*r) ⊆ Ω) (hb : b ∈ ball a r)
    (hz : ∀ᵐ y, y ∈ ball b (2*δ) → h y = 0) :
    ∀ᵐ y, y ∈ ball a δ → h y = 0 := by
  apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hi.locallyIntegrableOn _)
  intro f hf hc hs
  let g := fun z => f (a-z)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.sub contDiff_id)
  have hk : HasCompactSupport g := hc.comp_homeomorph (Homeomorph.subLeft a)
  have hsub : tsupport g ⊆ ball 0 δ := by
    intro p hp
    have hm : a-p ∈ ball a δ := hs (reflect_support a hp)
    rw [mem_ball,show a-p = -p+a by abel,dist_add_self_left, norm_neg] at hm
    rwa [mem_ball,dist_zero_right]
  have ha := hh.local_convolution hi hd hu hg hk hsub
  have he : convolve h g =ᶠ[𝓝 b] (fun _ => 0) := by
    filter_upwards [ball_mem_nhds b hδ] with p hp
    unfold convolve
    refine Eq.trans (integral_congr_ae ?_) (integral_zero _ _)
    filter_upwards [hz] with y hy
    by_cases hyb : y ∈ ball b (2*δ)
    · rw [hy hyb,zero_mul]
    · have hzero : p-y ∉ tsupport g := by
        intro hm
        have hdist := hsub hm
        rw [mem_ball,dist_zero_right,← dist_eq_norm,dist_comm] at hdist
        apply hyb
        rw [mem_ball] at hp ⊢
        linarith [dist_triangle y p b]
      rw [image_eq_zero_of_notMem_tsupport hzero,mul_zero]
  have h0 : convolve h g a = 0 :=
    ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_ball hb he
      (mem_ball_self (hδ.trans_le hd))
  simp only [convolve,g,sub_sub_cancel] at h0
  simpa only [smul_eq_mul,mul_comm] using h0

/-- Weak unique continuation on a connected open set. -/
theorem WeakHarmonic.unique {h : Plane → ℝ} (hh : WeakHarmonic Ω h)
    (hi : LocallyIntegrable h) (ho : IsOpen Ω) (hp : IsPreconnected Ω)
    (hd : IsOpen D) (hne : D.Nonempty) (hs : D ⊆ Ω)
    (hz : ∀ᵐ y, y ∈ D → h y = 0) : ∀ᵐ y, y ∈ Ω → h y = 0 := by
  let U := {V : Set Plane | IsOpen V ∧ ∀ᵐ y, y ∈ V → h y = 0}
  let A := ⋃ v : U, v.val
  have hA : IsOpen A := isOpen_iUnion fun v => v.property.1
  have h0 : ∀ᵐ y, y ∈ A → h y = 0 := by
    obtain ⟨T,hT,hcover⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun v : U => v.val) (fun v => v.property.1)
    have h' : ∀ᵐ y, ∀ v ∈ T, y ∈ v.val → h y = 0 :=
      (ae_ball_iff hT).mpr (fun v _ => v.property.2)
    filter_upwards [h'] with y hy hya
    rw [show A = _ from hcover.symm] at hya
    obtain ⟨v,hv,hm⟩ := mem_iUnion₂.mp hya
    exact hy v hv hm
  have hcovered : Ω ⊆ A ∪ (closure A)ᶜ := by
    intro a ha
    by_cases hc : a ∈ closure A
    · left
      obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp ho a ha
      let r := R/2
      have hr : 0 < r := half_pos hR
      obtain ⟨b,hb,hbA⟩ := mem_closure_iff.mp hc _ isOpen_ball (mem_ball_self hr)
      obtain ⟨s,hs',hbs⟩ := Metric.isOpen_iff.mp hA b hbA
      let δ := min r (s/2)
      have hδ : 0 < δ := lt_min hr (half_pos hs')
      have h₁ : ball a (2*r) ⊆ Ω := by rwa [show 2*r = R by unfold r; ring]
      have h₂ : ball b (2*δ) ⊆ A := (ball_subset_ball
        (by linarith [show δ ≤ s/2 from min_le_right _ _])).trans hbs
      have he := continue_ball hh hi hδ (min_le_left _ _) h₁ hb
        (h0.mono fun _ hq hq' => hq (h₂ hq'))
      exact mem_iUnion.mpr ⟨⟨ball a δ,isOpen_ball,he⟩,mem_ball_self hδ⟩
    exact Or.inr hc
  obtain ⟨x,hx⟩ := hne
  have hall := hp.subset_left_of_subset_union hA isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hcovered
    ⟨x,hs hx,mem_iUnion.mpr ⟨⟨D,hd,hz⟩,hx⟩⟩
  exact h0.mono fun _ hy hy' => hy (hall hy')

end Planar.Interior
