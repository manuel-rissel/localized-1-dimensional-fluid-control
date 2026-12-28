module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Overlap.Pairing
public import Planar.TwoDisk.Interactions

/-! # The shrinking lens argument in the bounded fluid

The scalar annihilator of the curl space extends by zero to the
plane. The three-direction stress argument annihilates every mixed
interaction in the smaller disk. Testing the same stream twice then
gives the local self-interactions of (4.7).
-/

@[expose] public noncomputable section
namespace Planar.Overlap
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Shifts Planar.Interior.TwoDisk
open Planar.Interior.WallEvolution
open scoped ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {E : Submodule ℝ (X Ω)}
  {p z : Plane} {s r ρ : ℝ}

private theorem field_inside {D : Set Plane} {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ D) :
    Supported D (Extension.field f) :=
  ⟨Extension.field_smooth hf,hc.of_isClosed_subset (isClosed_tsupport _) (field_support f),
    (field_support f).trans hs,Extension.field_div hf⟩

theorem wall_interactions (hc : IsClosed (E : Set (X Ω))) (hi : Interacts dom E)
    (hs : 0 < s) (hsr : s < r) (hr : r < ρ)
    (hp : disk p r ⊆ Ω) (hz : disk z (4*ρ) ⊆ Ω)
    (hd : Disjoint (tsupport (vortex s p)) (disk z (4*ρ)))
    (ht : ∀ x ∈ disk z (3*ρ), relocate p x (vortex s p) - vortex s p ∈ wall E) :
    PatchInteractions E (disk z (ρ-r)) := by
  have hD := (subdisk_same (sub_pos.mpr hr) (show ρ-r ≤ 4*ρ by linarith)).trans hz
  intro f g hf hfc hfs hg hgc hgs
  apply hasCurl_of_kills dom hc hf hfc (hfs.trans hD) hg
  intro ψ hy
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr
    ((measure_mono subset_closure).trans_lt dom.bounded.isCompact_closure.measure_lt_top).ne
  have hψ : IntegrableOn (⇑ψ) Ω := (Lp.memLp ψ).integrable (by norm_num)
  have hl : LocallyIntegrable (Ω.indicator ⇑ψ) volume :=
    (hψ.integrable_indicator dom.isOpen.measurableSet).locallyIntegrable
  rw [← mixed_fields]
  exact geometric_pairing hl
    (fun _ _ hu hv ha hb hc' => kills dom.isOpen hy (wall_interacts hi hu hv ha hb hc'))
    hs hsr hr hp hz hd ht (field_inside hf hfc hfs) (field_inside hg hgc hgs)

theorem wall_local (hc : IsClosed (E : Set (X Ω))) (hi : Interacts dom E)
    (hs : 0 < s) (hsr : s < r) (hr : r < ρ)
    (hp : disk p r ⊆ Ω) (hz : disk z (4*ρ) ⊆ Ω)
    (hd : Disjoint (tsupport (vortex s p)) (disk z (4*ρ)))
    (ht : ∀ x ∈ disk z (3*ρ), relocate p x (vortex s p) - vortex s p ∈ wall E) :
    LocalConvections E (disk z (ρ-r)) := by
  apply (local_iff_patch (sub_pos.mpr hr)).mpr
  intro f hf hk hfD
  obtain ⟨v,hv,he⟩ := wall_interactions hc hi hs hsr hr hp hz hd ht f f hf hk hfD hf hk hfD
  refine ⟨(1/2 : ℝ) • v,E.smul_mem _ hv,?_⟩
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul (1/2 : ℝ) (curl Ω v),he] with x hx hx'
  rw [hx,Pi.smul_apply,hx',smul_eq_mul,Moments.selfCurl_eq,Moments.bracket]
  ring

end Planar.Overlap
