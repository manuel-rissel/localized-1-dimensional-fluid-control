module
public import SingleControl.InteriorBridgeMean

/-! # Rank test for the bounded-domain return spaces -/

@[expose] public noncomputable section
namespace SingleControl.InteriorBridge.Scales
open Set Filter Metric MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial Planar Planar.Interior Shifts TwoDisk WallEvolution
open scoped Topology ContDiff
local notation "Field" => Plane → Plane

variable {O : Set Plane} {E : Submodule ℝ (Field)} {A : Annuli}
  {s t : Finset ℕ} {n : ℕ} {p y z : Plane} {ρ : ℝ}

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {j : X Ω →L[ℝ] V} {W : Submodule ℝ V}
  {U : Submodule ℝ (X Ω)} {kind : Energy.Forcing}

theorem local_of_many (hc : IsClosed (W : Set V)) (hs : Energy.Stable dom j kind W)
    (h : Many Ω (wall (W.comap j.toLinearMap)) A) : Energy.Local j W := by
  obtain ⟨p,ρ,hρ,hD,hp⟩ := h.pairing dom.isOpen
  have hsub := subset_closure.trans hD
  let U := W.comap j.toLinearMap
  have hc' : IsClosed (U : Set (X Ω)) := hc.preimage j.continuous
  have hi := interacts hc' hs.pull
  refine ⟨p,ρ,hρ,hD,(lemma_6_1 dom hρ hsub hc').mpr ?_⟩
  apply localCurls_of_interactions dom (disk_open _ _) (disk_preconnected _ _)
    (disk_nonempty _ hρ) hsub hc'
  intro f g hf hfc hfs hg hgc _
  apply hasCurl_of_kills dom hc' hf hfc (hfs.trans hsub) hg
  intro w hw
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr
    ((measure_mono subset_closure).trans_lt dom.bounded.isCompact_closure.measure_lt_top).ne
  have hw' : IntegrableOn (⇑w) Ω := (Lp.memLp w).integrable (by norm_num)
  refine hp _ (hw'.integrable_indicator dom.isOpen.measurableSet).locallyIntegrable
    ?_ f g hf hfc hfs hg hgc
  intro u v hu hv hsteady hum hvm
  exact kills dom.isOpen hw (wall_interacts hi hu hv hsteady hum hvm)

/-- The rank test for either topology and either force rule. No restriction
on the circulation of the inputs is needed in this argument. -/
theorem bounded_rank (dom : Domain Ω Γ) (j : X Ω →L[ℝ] V) (kind : Energy.Forcing)
    (H : Set (X Ω)) (a : Annuli) :
    let E := Energy.space dom j kind H
    let U := wall (E.comap j.toLinearMap)
    (Energy.Local j E ↔ FiniteRank Ω U) ∧ (Energy.Local j E ↔ Many Ω U a) := by
  obtain ⟨_,hc,hs⟩ := Energy.admissible_space dom j kind H
  have h₁ := finite_of_local (j := j) dom hc
  have h₂ := local_of_many (A := a) hc hs
  exact ⟨⟨h₁,fun h => h₂ (h.many a)⟩,⟨fun h => (h₁ h).many a,h₂⟩⟩

end SingleControl.InteriorBridge.Scales
