module
public import SingleControl.WallControl

/-! # Local observations and simultaneous steering by one boundary profile

The availability proof for the inlet density provides the same control family
before any observation is specified. This lets us interpolate a local nonlinear
map and also approximate a compact set of targets uniformly for bounded data.
-/

@[expose] public noncomputable section
namespace SingleControl.Wall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ}

/-- The proof for the standard inlet gives local traces for every harmonic lift.
This is the single-trace property at viscosity one. -/
theorem standard_local_traces (dom : Domain Ω Γ) (p : Densities c) {Y : H Ω}
    (hY : ProfileLift p Y) : LocalTraces dom c Y p.u := by
  have build : Signed.OnGrid := Signed.CompactGrid.onGrid (Calibration.Clocked.compact Signed.physical_clock)
  obtain ⟨t, B, i, _⟩ := Separate.populated_band p
  have he : interior (closure Ω) = Ω := Subset.antisymm (SingleControl.Chart.regular_open dom)
    (dom.isOpen.interior_eq.symm.subset.trans (interior_mono subset_closure))
  generalize h : closure Ω = A at he
  subst Ω
  exact (build.copies dom h hY B).packets.local_traces i

/-- One lift supports both local trace approximation and interior rearrangement. -/
theorem standard_realizations (dom : Domain Ω Γ) (p : Densities c) :
    ∃ Y : H Ω, ProfileLift p Y ∧ LocalTraces dom c Y p.u ∧ Elementary dom c Y p.u := by
  obtain ⟨Y, hY⟩ := harmonic_lift dom p
  have hl := standard_local_traces dom p hY
  exact ⟨Y, hY, hl, Signed.elementary hY hl⟩

theorem standard_test_control (dom : Domain Ω Γ) (p : Densities c) :
    TestControl dom p p.u := by
  obtain ⟨Y, hY, hl, hm⟩ := standard_realizations dom p
  exact hl.testControl hm hY (Inlet.inlet_trace p) (Signed.nonzero p)

/-- Nonlinear boundary observation on a neighborhood of the target.
Only values of G in that neighborhood enter the conclusion. -/
theorem one_boundary_profile_nonlinear (dom : Domain Ω Γ) (p : Densities c)
    {ν T b ε ζ : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (ht : b < T) (hε : 0 < ε) (hζ : 0 < ζ)
    {x : H Ω} (hx : x ∈ Solenoidal Ω) {F : ℝ → H Ω}
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    {k : ℕ} (G : X Ω → EuclideanSpace ℝ (Fin k)) (v : X Ω)
    {U : Set (X Ω)} (hU : U ∈ 𝓝 v) (hG : ContDiffOn ℝ 1 G U)
    (hsurj : Function.Surjective (fderiv ℝ G v)) :
    ∃ (α : ℝ → ℝ) (u : Motion p p.u ν T F α) (y : X Ω),
      ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      (∫ t in (0:ℝ)..T, α t) = 0 ∧
      sSup ((fun t => |∫ s in (0:ℝ)..t, α s|) '' Icc 0 T) < ζ ∧
      u.U 0 = x ∧ u.U T = val Ω y ∧ y ∈ U ∧ ‖y-v‖ < ε ∧ G y = G v := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  have hc : ∀ᶠ y in 𝓝 v, ContinuousAt G y :=
    (eventually_eventually_nhds.mpr hU).mono fun _ hy => hG.continuousOn.continuousAt hy
  have hd := ((hG.differentiableOn one_ne_zero).differentiableAt hU).hasFDerivAt
  have hs := standard_test_control dom p ν T b ζ hν hb ht hζ x hx F hF
  obtain ⟨α, ha, y, ⟨u, h₀, hT⟩, he, heq⟩ :=
    hs.exact_nonlinear (mem_singleton (x, F)) hc hd hsurj (lt_min hε hr)
  obtain ⟨he', hr'⟩ := lt_min_iff.mp he
  exact ⟨α, u, y, ha.smooth, ha.compact, ha.support, ha.zero, ha.sup_lt (hb.trans ht.le),
    h₀, hT, hsub (Metric.mem_ball.mpr (by rwa [dist_eq_norm])), he', heq⟩

/-- For the standard inlet the selector only depends on the target. Its support
and the error margin are common to the whole ball of initial data and every
representative of every force in the compact set. -/
theorem one_boundary_profile_simultaneous (dom : Domain Ω Γ) (p : Densities c)
    {ν T b ε ζ : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (ht : b < T) (hε : 0 < ε) (hζ : 0 < ζ)
    (R : ℝ) {V : Set (X Ω)} (hV : IsCompact V)
    {B : Set (Reset.Drive Ω T)} (hB : IsCompact B) :
    ∃ α : V → ℝ → ℝ, Family V T b ζ α ∧ ∃ γ < ε,
      ∀ x ∈ Solenoidal Ω, ‖x‖ ≤ R → ∀ f ∈ B, ∀ F : ℝ → H Ω,
        ⇑f =ᵐ[volume.restrict (Ioo 0 T)] F →
        ∃ U : C(V, X Ω), ∀ v : V, Ends p p.u ν T x F (α v) (U v) ∧ ‖U v - v.val‖ ≤ γ := by
  let D : Set (H Ω × (ℝ → H Ω)) :=
    {r | r.1 ∈ Solenoidal Ω ∧ ‖r.1‖ ≤ R ∧ ∃ f ∈ B, ⇑f =ᵐ[time T] r.2}
  have hD : BoundedData T D := by
    obtain ⟨S, hS⟩ := hB.bddAbove_image
      (f := fun f : Reset.Drive Ω T => ‖f‖ ^ 2) (continuous_norm.pow 2).continuousOn
    refine ⟨R ^ 2, S, ?_⟩
    rintro r ⟨hx, hr, f, hf, hF⟩
    refine ⟨hx, (memLp_congr_ae hF).mp (Lp.memLp f), pow_le_pow_left₀ (norm_nonneg _) hr 2, ?_⟩
    have he : Reset.cost r.2 0 T = Reset.cost (⇑f) 0 T := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hF] with t ht'
      rw [ht']
    rw [he, Reset.full_cost]
    exact hS (mem_image_of_mem _ hf)
  have htail : CompactTail 0 (T-0) D := by
    rw [sub_zero]
    refine ⟨B, hB, ?_⟩
    rintro r ⟨_, _, f, hf, hF⟩
    exact ⟨f, hf, by simpa only [zero_add] using hF⟩
  let : CompactSpace V := isCompact_iff_compactSpace.mp hV
  obtain ⟨Y, hY, hl, hm⟩ := standard_realizations dom p
  obtain ⟨α, hα, γ, hγ, hsteer⟩ := hl.simultaneous hm hY (Inlet.inlet_trace p)
    (Signed.nonzero p) hν hb ht (s := 0) ⟨le_rfl, hb.trans_lt ht⟩ hD htail hζ
    (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X Ω)) hε
  refine ⟨α, hα, γ, hγ, ?_⟩
  intro x hx hr f hf F hF
  rw [restrict_Ioo_eq_restrict_Icc] at hF
  obtain ⟨U, hu, hclose⟩ := hsteer (x, F) ⟨hx, hr, f, hf, hF⟩
  exact ⟨U, fun v => ⟨hu v, hclose v⟩⟩

end SingleControl.Wall
