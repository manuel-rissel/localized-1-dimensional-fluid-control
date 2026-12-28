module

public import SingleControl.EnergyTorusStep

/-! # Smooth insertion with a time-dependent Euler force in the available space -/

@[expose] public noncomputable section
namespace SingleControl.Energy.Torus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open Families PairedReference ForcedSpace ForcedEvolution PairedMesh
open PhysicalForcedReference DerivativeEnergyNorm HigherEnergyEvolution ForcedStability
open ScalarForcing ScalarForcing.Insertion

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {m : ℕ} {ν T h : ℝ} {D : SmoothFreeEvolution.Data ν} {Q : ℝ → ℝ}
    {e : Evolution C(K,phase m)}

open CanonicalLinearizedProjection (Family)
variable {F : Family} {Y : ℝ → SmoothField}

section
variable {τ s ε : ℝ}

theorem forced_reverse (hν : 0 < ν) (hm : 1 ≤ m) (H : Model e hν D Q)
    (hs : 0 ≤ s) (hlt : s < τ) (hY : Driven F τ Y) (hF : ∀ t ∈ Icc 0 τ, realize m (field F t) ∈ ambient e H.idle)
    (hA : Act e (Y 0)) (hε : 0 < ε) :
    ∃ η > 0, ∃ B, Act e (Y s - B) ∧
      ∀ V : K → ℝ → SmoothField, (range V).Finite →
      (∀ p, Coast.Affine ν τ (fun t => -Y (τ-t)) (V p)) →
      Step e (τ+s) (-Y τ) B (fun p => V p 0) (fun p => V p (τ-s)) η ε := by
  have hτ := hs.trans_lt hlt
  rcases hs.eq_or_lt with rfl | hpos
  · obtain ⟨η,hη,hrev⟩ := forced_step hν hm H hτ hY.reverse (fun t ht => by
      rw [field_reflect]; exact hF _ (reflected ht)) hε
    refine ⟨η,hη,-Y 0,hA.sub hA.neg,?_⟩
    intro V hf hv
    simpa only [add_zero,sub_zero,sub_self] using hrev V hf hv
  obtain ⟨ρ,hr,hfirst⟩ := forced_step hν hm H hpos (hY.initial hlt.le)
    (fun t ht => hF t ⟨ht.1,ht.2.trans hlt.le⟩) hε
  obtain ⟨η,hη,hrev⟩ := forced_step hν hm H hτ hY.reverse (fun t ht => by
      rw [field_reflect]; exact hF _ (reflected ht)) (by positivity : 0 < ρ/4)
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

end

/-- A reverse passage followed by a forward passage, with a perturbation
at the specified time. The endpoints of the background need not agree. -/
theorem insert_forced (hν : 0 < ν) (hm : 1 ≤ m) (H : Model e hν D Q)
    {τ s : ℝ} {Z : ℝ → SmoothField} (hs : 0 ≤ s) (hlt : s < τ)
    (hY : Driven F τ Y) (hF : ∀ t ∈ Icc 0 τ, realize m (field F t) ∈ ambient e H.idle) (hstart : realize m (Y 0) ∈ ambient e H.idle)
    (hend : realize m (Y τ) ∈ ambient e H.idle)
    (hZ : Coast.Homogeneous (τ-s) (fun t => Y (s+t)) Z)
    (hZ₀ : realize m (Z 0) ∈ ambient e H.idle) :
    realize m (Z (τ-s)) ∈ ambient e H.idle := by
  have hτ := hs.trans_lt hlt
  have htail := sub_pos.mpr hlt
  have hmean := (homogeneous_mean htail.le (hY.tail hs).sol hZ).trans
    ((PhysicalControlMomentum.momentum_realize_zero_iff m (Z 0)).mp (momentum_zero hZ₀))
  have hexist := affine (ConstructedSmoothEvolution.smoothForce ν hν) hν.le hτ hY.reverse
  let d : strong m := ⟨realize m (Z (τ-s)),(mem_strong_iff m _).mpr
    ⟨Z (τ-s),hZ.sol _ (right_mem_Icc.mpr htail.le),hmean,rfl⟩⟩
  apply (mem_ambient_iff e H.idle d).mpr
  intro U μ
  have hA := act_of_mem H.idle (hY.sol _ (left_mem_Icc.mpr hτ.le)) hstart
  have hBkg := act_of_mem H.idle (hY.sol _ (right_mem_Icc.mpr hτ.le)) hend
  have hIns := act_of_mem H.idle (hZ.sol _ (left_mem_Icc.mpr htail.le)) hZ₀
  apply Insertion.relates H.idle (add_pos (add_pos_of_pos_of_nonneg hτ hs) htail) hBkg.neg hBkg
  intro ε hε
  obtain ⟨ρ,hρ,hlast⟩ := forced_step hν hm H htail (hY.tail hs) (fun t ht => by
    rw [field_slide]; exact hF _ (shifted_time hs ht)) hε
  obtain ⟨η,hη,B,hB,hfirst⟩ := forced_reverse hν hm H hs hlt hY hF hA
    (by positivity : 0 < ρ/4)
  obtain ⟨V,hVf,hV,hnear⟩ := finite_affine U (lt_min (half_pos hη) (half_pos hε)) hexist
  obtain ⟨c,hcf,hc₀,hc₁⟩ := finite_amplitude μ (realize m (Z 0)) (realize m (Z (τ-s)))
    (by positivity : 0 < ρ/4) (half_pos hε)
  let G := fun q : (ℝ → SmoothField) × ℝ => fun t : ℝ => q.1 (τ-(s+t)) + q.2 • Z t
  let R := fun p : K => G (V p,c p)
  have hRf : (range R).Finite := ((hVf.prod hcf).image G).subset
    (range_subset_iff.mpr fun p => mem_image_of_mem G
      (show (V p,c p) ∈ (range V) ×ˢ (range c) from ⟨mem_range_self p,mem_range_self p⟩))
  have hR (p : K) : Coast.Affine ν (τ-s) (fun t => Y (s+t)) (R p) :=
    ((hV p).forward.tail hs).inject hZ (c p)
  have h₂ := hlast R hRf hR
  simp only [add_zero,add_sub_cancel] at h₂
  refine ⟨η,hη,fun p => V p 0,fun p => R p (τ-s),
    fun p => (hnear p).trans_le (min_le_left _ _),?_,?_⟩
  · intro p
    change dist (realize m (R p (τ-s)))
      ((U p).val + μ p • realize m (Z (τ-s))) < ε
    simp only [R,G,add_sub_cancel,sub_self,map_add,map_smul]
    exact (dist_add_add_le _ _ _ _).trans_lt
      ((add_lt_add ((dist_comm _ _).trans_lt ((hnear p).trans_le (min_le_right _ _)))
        (hc₁ p)).trans_eq (add_halves _))
  · apply Step.join (hfirst V hVf hV) h₂ (add_pos_of_pos_of_nonneg hτ hs) htail hρ hB hIns μ
    intro p
    simp only [R,G,add_zero,map_add,map_smul,dist_add_left]
    exact hc₀ p

/-- Insertion at any time, including either endpoint along a forced
Euler path. The input of the linearized motion is arbitrary. -/
theorem forced_mem (hν : 0 < ν) (hm : 1 ≤ m) (H : Model e hν D Q)
    {τ s : ℝ} {Z : ℝ → SmoothField} (hs : 0 ≤ s) (hle : s ≤ τ)
    (hY : Driven F τ Y) (hF : ∀ t ∈ Icc 0 τ, realize m (field F t) ∈ ambient e H.idle) (hstart : realize m (Y 0) ∈ ambient e H.idle)
    (hend : realize m (Y τ) ∈ ambient e H.idle)
    (hZ : Coast.Homogeneous (τ-s) (fun t => Y (s+t)) Z)
    (hZ₀ : realize m (Z 0) ∈ ambient e H.idle) :
    realize m (Z (τ-s)) ∈ ambient e H.idle := by
  rcases hle.eq_or_lt with he | hlt
  · rwa [he,sub_self]
  exact insert_forced hν hm H hs hlt hY hF hstart hend hZ hZ₀

end SingleControl.Energy.Torus
