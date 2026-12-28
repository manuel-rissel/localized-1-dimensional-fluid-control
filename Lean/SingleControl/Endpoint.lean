module

public import SingleControl.Evolution
public import SingleControl.PeriodicMatching

/-! # From simultaneous steering to exact wall observations

The reduction at the end of Section 12 uses compact sets of smooth
vorticities in finite-dimensional spaces. It retains the common support,
all derivative continuities and the primitive constraints. The generation
of the approximating controls is a separate analytic problem.
-/
@[expose] public noncomputable section
namespace SingleControl.Wall

open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl Planar.Approximation SingleControl.Inlet
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ}
  {T b ζ ν : ℝ} {α : ℝ → ℝ} {x : H Ω} {F : ℝ → H Ω}

/-- Compactness upgrades the pointwise strict inequality to the strict
supremum bound, including both endpoints. -/
theorem Admissible.uniform (ha : Admissible T b ζ α) (hT : 0 ≤ T) :
    ∃ r < ζ, ∀ t ∈ Icc (0:ℝ) T, |∫ s in (0:ℝ)..t, α s| ≤ r := by
  have hc := ha.smooth.continuous
  have hi : Continuous (fun t => ∫ s in (0:ℝ)..t, α s) := by
    exact continuous_iff_continuousAt.mpr fun t =>
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hi.abs.continuousOn
  exact ⟨_,ha.small t ht,fun _ hs => hm hs⟩

structure Family (K : Type) [TopologicalSpace K] (T b ζ : ℝ) (a : K → ℝ → ℝ) : Prop where
  valid : ∀ k, Admissible T b ζ (a k)
  common : ∃ J : Set ℝ, IsCompact J ∧ J ⊆ Ioo b T ∧ ∀ k, tsupport (a k) ⊆ J
  joint : ∀ n : ℕ, Continuous (fun z : K × ℝ => iteratedDeriv n (a z.1) z.2)

theorem Family.comp {K Q : Type} [TopologicalSpace K] [TopologicalSpace Q]
    {a : K → ℝ → ℝ} (h : Family K T b ζ a) (v : C(Q,K)) :
    Family Q T b ζ (fun q => a (v q)) := by
  obtain ⟨J,hJ,hj,hk⟩ := h.common
  exact ⟨fun q => h.valid _,⟨J,hJ,hj,fun q => hk _⟩,
    fun n => (h.joint n).comp ((v.continuous.comp continuous_fst).prodMk continuous_snd)⟩

theorem Family.endpoints {K : Type} [TopologicalSpace K] [CompactSpace K]
    {a : K → ℝ → ℝ} (h : Family K T b ζ a)
    (dom : Domain Ω Γ) (p : Densities c) (hφ : Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (hν : 0 < ν) (hb : 0 ≤ b) (hbt : b < T) (hx : x ∈ Solenoidal Ω)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) :
    ∃ U : C(K,X Ω), ∀ k, Ends p φ ν T x F (a k) (U k) := by
  obtain ⟨J,hJ,hj,hk⟩ := h.common
  have hf' : MemLp F 2 (volume.restrict (Icc 0 T)) := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hf
  have hT := hb.trans_lt hbt
  obtain ⟨d,hd,hdT,hs⟩ : ∃ d, 0 < d ∧ d < T ∧ J ⊆ Icc d T := by
    rcases J.eq_empty_or_nonempty with he|he
    · exact ⟨_,half_pos hT,half_lt_self hT,by simp [he]⟩
    obtain ⟨d,hd,hm⟩ := hJ.exists_isMinOn he continuous_id.continuousOn
    exact ⟨d,hb.trans_lt (hj hd).1,(hj hd).2,fun t ht => ⟨hm ht,(hj ht).2.le⟩⟩
  refine continuous_endpoints p hφ hne dom hν hd hdT hx hf' a (fun k => (h.valid k).smooth)
    (fun k => (hk k).trans hs) ?_ ?_
  · simpa only [iteratedDeriv_zero] using h.joint 0
  · simpa only [iteratedDeriv_one] using h.joint 1

/-- A simultaneous approximation on an arbitrary data set. A single signal
works at each parameter for all the data. The error margin is common. -/
def Steer (p : Densities c) (φ : ℝ → ℝ) (ν T b ζ : ℝ)
    (data : Set (H Ω × (ℝ → H Ω))) {K : Type} [TopologicalSpace K]
    (V : C(K,X Ω)) (ε : ℝ) : Prop :=
  ∃ (a : K → ℝ → ℝ), Family K T b ζ a ∧ ∃ γ < ε,
    ∀ d ∈ data, ∃ U : C(K,X Ω), (∀ k, Ends p φ ν T d.1 d.2 (a k) (U k)) ∧
      ∀ k, ‖U k - V k‖ ≤ γ

def testVelocity (dom : Domain Ω Γ) : (TestSpace Ω) →L[ℝ] X Ω :=
  (reconstruction dom.curl_bijective).toContinuousLinearMap.comp (TestSpace Ω).subtypeL

/-- The smooth finite-dimensional steering step of Section 12 restricted
to compactly supported vorticities. No observation is built into it. -/
def SteerTests (dom : Domain Ω Γ) (p : Densities c) (φ : ℝ → ℝ) (ν T b ζ : ℝ)
    (data : Set (H Ω × (ℝ → H Ω))) : Prop :=
  ∀ W : Set (TestSpace Ω), TestSet W → ∀ ε : ℝ, 0 < ε →
    Steer p φ ν T b ζ data (⟨fun w : W => testVelocity dom w.val,
      (testVelocity dom).continuous.comp continuous_subtype_val⟩ : C(W,X Ω)) ε

variable {dom : Domain Ω Γ} {data : Set (H Ω × (ℝ → H Ω))}

/-- A finite approximation of the target set is chosen *before* choosing
any pulse. The resulting selector remains independent of the input data. -/
theorem SteerTests.compact (hs : SteerTests dom p φ ν T b ζ data)
    {K : Type} [MetricSpace K] [CompactSpace K] (V : C(K,X Ω))
    {ε : ℝ} (hε : 0 < ε) : Steer p φ ν T b ζ data V ε := by
  have hd : DenseRange (testVelocity dom) :=
    dense_reconstruction _ (TestSpace Ω) (testSpace_dense dom.isOpen)
  obtain ⟨w,hw,he⟩ := finite_lift (testVelocity dom) hd V (half_pos hε)
  let R := Set.range w
  let f : C(K,R) := ⟨fun k => ⟨w k,k,rfl⟩,w.continuous.subtype_mk _⟩
  obtain ⟨a,ha,γ,hγ,hu⟩ := hs R hw _ (half_pos hε)
  refine ⟨_,ha.comp f,γ+ε/2,by linarith,?_⟩
  intro d hd
  obtain ⟨U,hU,hclose⟩ := hu d hd
  refine ⟨U.comp f,fun k => hU (f k),fun k => ?_⟩
  have ht := he k
  rw [dist_eq_norm] at ht
  exact (norm_sub_le_norm_sub_add_norm_sub (U (f k)) (testVelocity dom (w k)) (V k)).trans
    (add_le_add (hclose (f k)) ht.le)

theorem SteerTests.dense (hs : SteerTests dom p φ ν T b ζ data) (hx : (x,F) ∈ data) :
    DenseFamilies (Reach p φ ν T b ζ x F) := by
  intro K _ _ V δ hδ
  obtain ⟨a,ha,γ,hγ,h⟩ := hs.compact V hδ
  obtain ⟨U,hU,he⟩ := h _ hx
  exact ⟨U,fun k => ⟨a k,ha.valid k,hU k⟩,fun k => (he k).trans_lt hγ⟩

/-- Last step of the single-wall argument for an arbitrary finite-dimensional
linear observation, including redundant measurements. -/
theorem SteerTests.exact_linear (hs : SteerTests dom p φ ν T b ζ data)
    (hx : (x,F) ∈ data) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : X Ω →L[ℝ] E) (v : X Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ α, Admissible T b ζ α ∧ ∃ y, Ends p φ ν T x F α y ∧ ‖y-v‖ < ε ∧ L y = L v := by
  obtain ⟨y,⟨α,hα,hy⟩,he,hL⟩ := linear_match (hs.dense hx) L v hε
  exact ⟨α,hα,y,hy,he,hL⟩

theorem SteerTests.exact_nonlinear (hs : SteerTests dom p φ ν T b ζ data)
    (hx : (x,F) ∈ data) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : X Ω → E} {D : X Ω →L[ℝ] E} {v : X Ω}
    (hc : ∀ᶠ y in 𝓝 v, ContinuousAt G y) (hd : HasFDerivAt G D v)
    (hsurj : Function.Surjective D) {ε : ℝ} (hε : 0 < ε) :
    ∃ α, Admissible T b ζ α ∧ ∃ y, Ends p φ ν T x F α y ∧ ‖y-v‖ < ε ∧ G y = G v := by
  obtain ⟨y,⟨α,hα,hy⟩,he,hG⟩ := nonlinear_match (hs.dense hx) hc hd hsurj hε
  exact ⟨α,hα,y,hy,he,hG⟩

/-- The analytic sufficiency step that is still needed for a given profile.
This is a definition, with no proof or assumption added to the environment. -/
def TestControl (dom : Domain Ω Γ) (p : Densities c) (φ : ℝ → ℝ) : Prop :=
  ∀ ν T b ζ : ℝ, 0 < ν → 0 ≤ b → b < T → 0 < ζ →
    ∀ x ∈ Solenoidal Ω, ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Ioo 0 T)) →
    SteerTests dom p φ ν T b ζ {(x,F)}

theorem TestControl.controls (h : TestControl dom p φ) : Controls p φ := by
  intro ν T b ε ζ hν hb hbt hε hζ x hx F hf k _ L v
  exact linear_match ((h ν T b ζ hν hb hbt hζ x hx F hf).dense (mem_singleton _)) L v hε

end SingleControl.Wall
