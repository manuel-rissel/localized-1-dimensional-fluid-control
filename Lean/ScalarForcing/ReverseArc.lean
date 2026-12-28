module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.ArcJoin
public import ScalarForcing.ArcDynamics
public import ControlFoundations.ForcedCenters

/-!
# The reversed trajectory followed by the initial forward arc

Reversing a single affine solution supplies both comparison arcs, at
every smooth incoming centre. The entrance radius remains independent of
the choice of the finite collection. An insertion at time zero uses the
reversed trajectory alone and combines the two jumps at its endpoint.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing.Insertion

open Set Families ForcedSpace ForcedEvolution
open FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {m : ℕ} {ν τ s ε : ℝ}
    {D : SmoothFreeEvolution.Data ν} {Q : ℝ → ℝ} {e : Evolution C(K,phase m)}
    {Y : ℝ → SmoothField}

theorem reverse_then_initial (hν : 0 < ν) (hm : 1 ≤ m) (H : Model e hν D Q)
    (hs : 0 ≤ s) (hlt : s < τ) (hY : Coast.Euler τ Y)
    (hA : Act e (Y 0)) (hε : 0 < ε) :
    ∃ η > 0, ∃ B, Act e (Y s - B) ∧
      ∀ V : K → ℝ → SmoothField, (range V).Finite →
      (∀ p, Coast.Affine ν τ (fun t => -Y (τ-t)) (V p)) →
      Step e (τ+s) (-Y τ) B (fun p => V p 0) (fun p => V p (τ-s)) η ε := by
  have hτ := hs.trans_lt hlt
  rcases hs.eq_or_lt with rfl | hpos
  · obtain ⟨η,hη,hrev⟩ := step hν hm H hτ hY.reverse hε
    refine ⟨η,hη,-Y 0,hA.sub hA.neg,?_⟩
    intro V hf hv
    simpa only [add_zero,sub_zero,sub_self] using hrev V hf hv
  obtain ⟨ρ,hr,hfirst⟩ := step hν hm H hpos (hY.initial hlt.le) hε
  obtain ⟨η,hη,hrev⟩ := step hν hm H hτ hY.reverse (by positivity : 0 < ρ/4)
  refine ⟨η,hη,Y s,by rw [sub_self]; exact Act.zero H.idle,?_⟩
  intro V hf hv
  let f := fun v : ℝ → SmoothField => fun t : ℝ => v (τ-t)
  have hf' : (range (fun p => f (V p))).Finite := (hf.image f).subset
    (range_subset_iff.mpr fun p => mem_image_of_mem f (mem_range_self p))
  have hh := hfirst (fun p => f (V p)) hf'
    (fun p => (hv p).forward.initial hlt.le)
  have hr' := hrev V hf hv
  simp only [sub_zero,sub_self] at hr'
  apply Step.join hr' hh hτ hpos hr (hA.sub hA.neg) (Act.zero H.idle) 0
  intro p
  simp only [ContinuousMap.zero_apply,zero_smul,add_zero,f,sub_zero,dist_self]
  positivity

/-- Finite labels approximate the same continuous amplitude for both
the inserted and the transported velocity. Only the continuous amplitude
will be used for the physical pulse. -/
theorem finite_amplitude (μ : C(K,ℝ)) (X Y : Sobolev (m:ℝ))
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∃ c : K → ℝ, (range c).Finite ∧
      (∀ p, dist (μ p • X) (c p • X) < r) ∧
      (∀ p, dist (c p • Y) (μ p • Y) < t) := by
  let A := fun a : ℝ => {p : K | dist (μ p • X) (a • X) < r ∧ dist (a • Y) (μ p • Y) < t}
  have ho : ∀ a, IsOpen (A a) := fun _ =>
    (isOpen_lt ((μ.continuous.smul continuous_const).dist continuous_const) continuous_const).inter
    (isOpen_lt (continuous_const.dist (μ.continuous.smul continuous_const)) continuous_const)
  have ha : univ ⊆ ⋃ a, A a := by
    intro p _
    exact mem_iUnion_of_mem (μ p) (by simp only [A,mem_ofPred_eq,dist_self]; exact ⟨hr,ht⟩)
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover A ho ha
  have he : ∀ p, ∃ a ∈ S, p ∈ A a := by
    intro p
    obtain ⟨a,ha⟩ := mem_iUnion.mp (hS (mem_univ p))
    obtain ⟨has,hpa⟩ := mem_iUnion.mp ha
    exact ⟨a,has,hpa⟩
  choose c hc hc' using he
  exact ⟨c,S.finite_toSet.subset (range_subset_iff.mpr hc),
    fun p => (hc' p).1,fun p => (hc' p).2⟩

/-- Smooth affine solutions at finitely many centres. No parameter
regularity of the choice of solutions is required. -/
theorem finite_affine (U : C(K,phase m)) (hε : 0 < ε)
    (hexist : ∀ u : SmoothField, u ∈ solenoidalFields →
      ∃ V : ℝ → SmoothField, Coast.Affine ν τ Y V ∧ V 0 = u) :
    ∃ V : K → ℝ → SmoothField, (range V).Finite ∧
      (∀ p, Coast.Affine ν τ Y (V p)) ∧
      ∀ p, dist (U p).val (realize m (V p 0)) < ε := by
  obtain ⟨u,hu,hfin,hnear⟩ := centers U ε hε
  have he : ∀ a : SmoothField, ∃ V : ℝ → SmoothField, a ∈ solenoidalFields →
      Coast.Affine ν τ Y V ∧ V 0 = a := by
    intro a
    by_cases ha : a ∈ solenoidalFields
    · obtain ⟨V,hV⟩ := hexist a ha
      exact ⟨V,fun _ => hV⟩
    · exact ⟨0,fun h => (ha h).elim⟩
  choose V hV using he
  refine ⟨fun p => V (u p),(hfin.image V).subset
    (range_subset_iff.mpr fun p => mem_image_of_mem V (mem_range_self p)),
    fun p => (hV _ (hu p)).1,?_⟩
  intro p
  simp only [(hV _ (hu p)).2]
  exact hnear p

end ControlFoundations.ScalarForcing.Insertion
