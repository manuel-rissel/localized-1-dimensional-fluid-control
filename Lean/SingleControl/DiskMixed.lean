module
public import SingleControl.DiskBounded

/-!
# Interactions of two independently translated stream functions

Lemma 5.1 uses two possibly different test functions. The first translate
needs to range only over the intermediate disk when paired with a final
test. At such a centre its support misses all translates of the other
function centred outside the largest disk.
-/

@[expose] public noncomputable section
namespace SingleControl.Disk
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Shifts Moments TwoDisk WallEvolution
open scoped Topology ContDiff

variable {p : Plane} {r ρ : ℝ} {ψ χ f g H : Plane → ℝ}
local notation "euc" => Complex.equivRealProdCLM.symm

private theorem radius_bound (h : tsupport ψ ⊆ disk 0 r) :
    ∀ x ∈ tsupport ψ, Profile.sq x ≤ r^2 := by
  intro x hx
  have he : Profile.sq (x-0) < r^2 := h hx
  rw [sub_zero] at he
  exact he.le

private theorem misses_translate {u : Plane} {s R : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hR : s+r ≤ R)
    (hf : tsupport f ⊆ disk p s) (hψ : tsupport ψ ⊆ disk 0 r) (hu : u ∉ disk p R) :
    Disjoint (tsupport f) (tsupport (move ψ u)) := by
  apply Set.disjoint_left.mpr
  intro x hxf hxu
  apply hu
  rw [mem_disk (lt_of_lt_of_le (add_pos hs hr) hR)]
  have hx := (mem_disk hs).mp (hf hxf)
  have hux := move_radius hr (radius_bound hψ) hxu
  rw [dist_comm] at hux
  exact (dist_triangle (euc u) (euc x) (euc p)).trans_lt (by linarith)

/-- Duality step of Lemma 5.1. The two nonzero kernels can have arbitrary
sign and either can have zero integral. -/
theorem mixed_pairing (hi : LocallyIntegrable H volume) (hr : 0 < r) (hrρ : r < ρ)
    (hψ : ContDiff ℝ ∞ ψ) (hnψ : ψ ≠ 0) (hsψ : tsupport ψ ⊆ disk 0 r)
    (hχ : ContDiff ℝ ∞ χ) (hnχ : χ ≠ 0) (hsχ : tsupport χ ⊆ disk 0 r)
    (hp : ∀ u ∈ disk p (3*ρ), ∀ v ∈ disk p (3*ρ),
      (∫ x, H x * bracket (move ψ u) (move χ v) x) = 0)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ disk p (ρ-r))
    (hg : ContDiff ℝ ∞ g) (ht : HasCompactSupport g) :
    (∫ x, H x * bracket f g x) = 0 := by
  have hρ := hr.trans hrρ
  have hcψ := compact_of_radius hr (radius_bound hsψ)
  have hcχ := compact_of_radius hr (radius_bound hsχ)
  refine generate_all hi hψ hcψ hnψ hf hc ?_ hg ht
  intro u
  by_cases hu : u ∈ disk p ρ
  · have hψu : tsupport (move ψ u) ⊆ disk p (ρ+r) := by
      intro x hx
      rw [mem_disk (add_pos hρ hr)]
      exact (dist_triangle (euc x) (euc u) (euc p)).trans_lt (by
        linarith [move_radius hr (radius_bound hsψ) hx, (mem_disk hρ).mp hu])
    rw [bracket_symm]
    refine generate_all hi hχ hcχ hnχ (move_smooth hψ u) (move_compact hcψ u) ?_ hf hc
    intro v
    by_cases hv : v ∈ disk p (3*ρ)
    · exact hp u (subdisk_same hρ (by linarith) hu) v hv
    · rw [bracket_disjoint (misses_translate hr (add_pos hρ hr) (by linarith) hψu hsχ hv)]
      simp
  · rw [bracket_disjoint (misses_translate hr (sub_pos.mpr hrρ) (by linarith) hs hsψ hu)]
    simp

variable {Ω Γ : Set Plane}

/-- Lemma 5.1 in a bounded domain. Use the identity on V for order one
and the inclusion into the solenoidal energy space for order zero.
The curl uniquely determines the projected mixed velocity. -/
theorem lemma_5_1_bounded (dom : Domain Ω Γ)
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (j : X Ω →L[ℝ] A) {E : Submodule ℝ A} (hE : IsClosed (E : Set A))
    (hr : 0 < r) (hrρ : r < ρ) (hz : disk p (4*ρ) ⊆ Ω)
    (hψ : ContDiff ℝ ∞ ψ) (hnψ : ψ ≠ 0) (hsψ : tsupport ψ ⊆ disk 0 r)
    (hχ : ContDiff ℝ ∞ χ) (hnχ : χ ≠ 0) (hsχ : tsupport χ ⊆ disk 0 r)
    (hp : ∀ u ∈ disk p (3*ρ), ∀ v ∈ disk p (3*ρ),
      hasCurl (E.comap j.toLinearMap)
        (mixed (Extension.field (move ψ u)) (Extension.field (move χ v)))) :
    (∀ u v : Plane → Plane, Supported (disk p (ρ-r)) u → Supported (disk p (ρ-r)) v →
      hasCurl (E.comap j.toLinearMap) (mixed u v)) ∧
      LocalConvections (E.comap j.toLinearMap) (disk p (ρ-r)) := by
  let V := E.comap j.toLinearMap
  have hc : IsClosed (V : Set (X Ω)) := hE.preimage j.continuous
  have hd := sub_pos.mpr hrρ
  have hD := (subdisk_same hd (show ρ-r ≤ 4*ρ by linarith)).trans hz
  have hp' : PatchInteractions V (disk p (ρ-r)) := by
    intro f g hf hfc hfs hg hgc _
    apply hasCurl_of_kills dom hc hf hfc (hfs.trans hD) hg
    intro w hw
    let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr
      ((measure_mono subset_closure).trans_lt dom.bounded.isCompact_closure.measure_lt_top).ne
    have hi : IntegrableOn (⇑w) Ω := (Lp.memLp w).integrable (by norm_num)
    refine mixed_pairing (hi.integrable_indicator dom.isOpen.measurableSet).locallyIntegrable
      hr hrρ hψ hnψ hsψ hχ hnχ hsχ ?_ hf hfc hfs hg hgc
    intro u hu v hv
    rw [← mixed_fields]
    exact kills dom.isOpen hw (hp u hu v hv)
  have hlocal := (lemma_6_1 dom hd hD hc).mpr (localCurls_of_interactions dom
    (disk_open _ _) (disk_preconnected _ _) (disk_nonempty _ hd) hD hc hp')
  exact ⟨fun _ _ hu hv => local_mixed hd hlocal hu.smooth hu.compact hu.inside hu.sol
    hv.smooth hv.compact hv.inside hv.sol, hlocal⟩

end SingleControl.Disk
