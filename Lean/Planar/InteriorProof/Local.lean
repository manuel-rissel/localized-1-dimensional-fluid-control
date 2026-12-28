module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.Translate
public import Planar.InteriorProof.SeedDisks
public import Planar.InteriorProof.PropSeed

/-!
# The two radii of the mixed interaction argument

The dual argument proves membership directly. The only translates
tested are those with centres in the specified disk of radius 3ρ.
-/
@[expose] public noncomputable section
namespace Planar.Interior.Shifts

open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Moments
open scoped Topology ContDiff
variable {Ω Γ : Set Plane} {E : Submodule ℝ (X Ω)} {k : Plane → ℝ}
    {r ρ : ℝ} {z : Plane}

def pairs (E : Submodule ℝ (X Ω)) (k : Plane → ℝ) (z : Plane) (ρ : ℝ) :=
  ∀ u ∈ disk z (3*ρ), ∀ v ∈ disk z (3*ρ), hasCurl E (bracket (move k u) (move k v))

theorem local_interactions (dom : Domain Ω Γ) (hE : IsClosed (E : Set (X Ω)))
    (hr : 0 < r) (hrρ : r < ρ) (hsub : disk z (ρ-r) ⊆ Ω)
    (hk : ContDiff ℝ ∞ k) (ht : HasCompactSupport k)
    (hn : ∀ x, k x ≤ 0) (h₀ : k 0 < 0) (hb : ∀ x ∈ tsupport k, Profile.sq x ≤ r^2)
    (hp : pairs E k z ρ) : PatchInteractions E (disk z (ρ-r)) := by
  intro f g hf hc hs hg ht' hs'
  apply hasCurl_of_kills dom hE hf hc (hs.trans hsub) hg
  intro ψ hy
  let H := Ω.indicator ⇑ψ
  let P := fun b : Plane → ℝ => (∫ x, H x * b x) = 0
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr
    ((measure_mono subset_closure).trans_lt dom.bounded.isCompact_closure.measure_lt_top).ne
  have hi : IntegrableOn (⇑ψ) Ω := (Lp.memLp ψ).integrable (by norm_num)
  have hI : LocallyIntegrable H volume :=
    (hi.integrable_indicator dom.isOpen.measurableSet).locallyIntegrable
  refine nested_disks (P := P) hr hrρ hb hk (by simp [P])
    (fun u hu v hv => kills dom.isOpen hy (hp u hu v hv)) ?_ f g hf hc hs hg ht' hs'
  intro u hu hc' hall v hv hv'
  exact generate hI hk ht hn h₀ hu hc' hall hv hv'

theorem seed_local (dom : Domain Ω Γ) (hE : IsClosed (E : Set (X Ω)))
    (hr : 0 < r) (hrρ : r < ρ) (hsub : disk z (ρ-r) ⊆ Ω)
    (hp : pairs E (Seed.stream r) z ρ) : LocalCurls E (disk z (ρ-r)) :=
  localCurls_of_interactions dom (disk_open z _) (disk_preconnected z _)
    (disk_nonempty z (sub_pos.mpr hrρ)) hsub hE
    (local_interactions dom hE hr hrρ hsub (Seed.stream_smooth r) (Seed.stream_compact hr)
      (Seed.stream_nonpos r) (Seed.stream_neg hr) (fun _ => Seed.stream_support) hp)

end Planar.Interior.Shifts
