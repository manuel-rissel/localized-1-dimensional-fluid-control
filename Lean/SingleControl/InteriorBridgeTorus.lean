module
public import SingleControl.InteriorBridgeCriterion
public import SingleControl.EnergyTorus
public import SingleControl.DiskMixedTorus

/-! # The finite-rank test on an arbitrary nonempty flat chart -/

@[expose] public noncomputable section
namespace SingleControl.InteriorBridge.Scales
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl Planar.TorusCriterion
open RealSmoothSobolev (SmoothField realize)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open SmoothCurlSeparation (lifted realize_mem_lifted closed_lifted)
open LocalTorusForcing (toTorus)
open Planar.Interior
open TwoDisk (Supported)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
local notation "P" => (ℝ × ℝ)
local notation "𝔻" => Shifts.disk

variable {m : ℕ} {H : Submodule ℝ SmoothField} {E : Submodule ℝ (Sobolev (m:ℝ))}
  {k : Energy.Forcing} {O : Set P} {a : Annuli}

/-- Local saturation gives rank zero in every nonempty chart. -/
theorem finite_torus (hm : m ≤ 1) (ho : Flat O) (hn : O.Nonempty)
    (h : strong m ≤ E) : FiniteRank O (chartSpace O (lifted E hm)) := by
  obtain ⟨p,ρ,hρ,hD⟩ := Planar.Profile.choose_disk ho.isOpen hn
  have hd : closure (𝔻 p ρ) ⊆ O :=
    (TwoDisk.closure_disk_small hρ (show ρ < 3*ρ by linarith)).trans (fun x hx => hD x hx)
  let U := chartSpace O (lifted E hm)
  have hh : Submodule.span ℝ (U.mkQ '' Streams (𝔻 p ρ)) ≤ Submodule.span ℝ {0} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨f,hf,hfc,hfs,rfl⟩,rfl⟩
    have hu : Supported O (LocalizedBoundary.Extension.field f) :=
      ⟨LocalizedBoundary.Extension.field_smooth hf,
        hfc.of_isClosed_subset (isClosed_tsupport _) (WallEvolution.field_support _),
        (WallEvolution.field_support _).trans (hfs.trans (subset_closure.trans hd)),
        LocalizedBoundary.Extension.field_div hf⟩
    have hv : LocalizedBoundary.Extension.field f ∈ U := (ho.rep hu).mem.mpr
      ((realize_mem_lifted hm _).mpr (h ((mem_strong_iff m _).mpr
        ⟨_,wrap_sol hu,wrap_mean hu,rfl⟩)))
    rw [← Submodule.ker_mkQ U,LinearMap.mem_ker] at hv
    rw [hv]
    exact Submodule.zero_mem _
  exact ⟨p,ρ,hρ,hd,Module.Finite.of_injective
    (Submodule.inclusion hh) (Submodule.inclusion_injective hh)⟩

theorem torus_of_many (hm : m ≤ 1) (ho : Flat O) (hc : IsClosed (E : Set (Sobolev (m:ℝ))))
    (hs : Energy.Torus.Stable m k E) (hz : ∀ v : SmoothField, realize m v ∈ E → physicalMean v = 0)
    (h : Many O (chartSpace O (lifted E hm)) a) : Energy.Torus.Local m E := by
  obtain ⟨p,ρ,hρ,hD,hp⟩ := h.pairing ho.isOpen
  have hc' := closed_lifted hc hm
  have he := realize_mem_lifted (A := E) hm
  have hz' (v : SmoothField) (hv : realize 1 v ∈ lifted E hm) := hz v ((he v).mp hv)
  have hint := mixed_of_returns hc' (hs.pull hm) hz'
  let r := min ρ (1/4)
  have hr : 0 < r := lt_min hρ (by norm_num)
  have hsub := TwoDisk.subdisk_same (c := p) hr (show r ≤ ρ from min_le_left _ _)
  have hd := (closure_mono hsub).trans hD
  refine ⟨p,r,hr,by linarith [show r ≤ 1/4 from min_le_right _ _],?_⟩
  intro U hu hU
  rw [B,map_smul]
  apply E.smul_mem
  obtain ⟨u,hsu,heU⟩ := ho.unwrap hr hd hu hU
  apply (he _).mp
  apply (Separation.mem_iff_all_annihilators_vanish _ hc' _).mpr
  intro φ hφ
  obtain ⟨D,hi,hpair⟩ := mixed_density ho φ
  rw [heU.unique (ho.rep (hsu.mono (subset_closure.trans hd))),hpair]
  obtain ⟨f,hf,hfc,hfs,hf'⟩ := TwoDisk.stream hsu.smooth hsu.compact hsu.sol hr hsu.inside
  rw [← hf',TwoDisk.mixed_fields]
  exact hp D hi (interaction_pairing ho hint hφ hpair) _ _ hf hfc (hfs.trans hsub) hf hfc

/-- Rank test, both Sobolev topologies and both return-force rules. -/
theorem torus_rank (hm : m ≤ 1) (k : Energy.Forcing) (hH : H ≤ (strong m).comap (realize m))
    (ho : Flat O) (hn : O.Nonempty) (a : Annuli) :
    let E := Energy.Torus.space m k H
    let U := chartSpace O (lifted E hm)
    (Energy.Torus.Local m E ↔ FiniteRank O U) ∧ (Energy.Torus.Local m E ↔ Many O U a) := by
  obtain ⟨_,hc,hs⟩ := Energy.Torus.admissible_space m k H
  have hz := Energy.Torus.mean_zero (k := k) hH
  have h₁ (h : Energy.Torus.Local m (Energy.Torus.space m k H)) :=
    finite_torus hm ho hn (Energy.Torus.local_sources hm hc hs hz h)
  have h₂ := torus_of_many (a := a) hm ho hc hs hz
  exact ⟨⟨h₁,fun h => h₂ (h.many a)⟩,⟨fun h => (h₁ h).many a,h₂⟩⟩

end SingleControl.InteriorBridge.Scales
