module
public import SingleControl.DiskInteractions
public import SingleControl.Interior

/-! # The two-disk criterion for a bounded domain -/
@[expose] public noncomputable section
namespace SingleControl.Disk
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Shifts Metric TwoDisk
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1500000
variable {Ω Γ O B : Set Plane} {m n y d q α β w : ℂ} {b R L κ η ρ r : ℝ}
  {A M C v : Plane → Plane} {E : Submodule ℝ (Plane → Plane)}
local notation "χ" => Complex.equivRealProdCLM

open WallEvolution Dependency

/-- The full disk around the seed belongs to the planar control chart. -/
theorem Arrangement.chart (h : Arrangement O m n b R L κ η A M C) :
    disk (χ n) (4*(R/4)) ⊆ O :=
  (subdisk_same (by linarith [h.geo.radius]) (by linarith [h.geo.bound])).trans
    ((h.geo.inner h.geo.orbit).trans h.inside)

theorem criterion {dom : Domain Ω Γ} {w : X Ω} {p : Plane} (hρ : 0 < ρ)
    (hD : disk p (4*ρ) ⊆ Ω) (hC : Supported (disk p ρ) C)
    (hn : C ≠ 0) (hs : Steady C)
    (ht : ∀ x ∈ disk p (3*ρ), relocate p x C - C ∈ wall (generated dom {w})) :
    LocallySaturating dom {w} := by
  obtain ⟨r,hr,hb,h⟩ := shrink hρ hC.compact hC.inside
  have hc := Returns.closed (rule dom) {w}
  have hstable := Returns.stable (rule dom) {w}
  exact ⟨p,ρ-r,sub_pos.mpr hb,(closure_disk_small (sub_pos.mpr hb) (by linarith)).trans hD,
    local_wall hc (interacts hc hstable) hr hb hD {hC with inside := h} hn hs ht⟩

theorem wall_control (dom : Domain Ω Γ) (hi : O ⊆ Ω) (hu : Supported O v)
    (h : ∀ E : Submodule ℝ (X Ω), IsClosed (E : Set (X Ω)) →
      Returns.Stable (rule dom) E → v ∈ wall E →
      ∃ (p : Plane) (ρ : ℝ) (C : Plane → Plane), 0 < ρ ∧ disk p (4*ρ) ⊆ Ω ∧
        Supported (disk p ρ) C ∧ C ≠ 0 ∧ Steady C ∧
        ∀ x ∈ disk p (3*ρ), relocate p x C - C ∈ wall E) :
    ∃ w : X Ω, ⇑(val Ω w) =ᵐ[volume.restrict Ω] vectorEquiv ∘ v ∧
      LocallySaturating dom {w} ∧ SingleControl.Interior.Controls Ω (val Ω w) := by
  obtain ⟨w,he,_⟩ := (hu.mono hi).jet dom
  have hw : v ∈ wall (generated dom {w}) :=
    ⟨w,Returns.contains (rule dom) {w} (mem_singleton w),he⟩
  obtain ⟨_,_,_,hρ,hD,hC,hn,hs,ht⟩ := h _ (Returns.closed (rule dom) {w})
    (Returns.stable (rule dom) {w}) hw
  have hsat := criterion hρ hD hC hn hs ht
  have ht' : tsupport (vectorEquiv ∘ v) ⊆ tsupport v := by
    apply closure_mono
    exact fun _ hx hzero => hx (by rw [Function.comp_apply,hzero,map_zero])
  have hc := hu.compact.of_isClosed_subset (isClosed_tsupport _) ht'
  have hsm := vectorEquiv.contDiff.comp hu.smooth
  have hd : ∀ x, divergence (vectorEquiv ∘ v) x = 0 := by
    intro x
    rw [divergence,Fin.sum_univ_two,(TwoDisk.derivatives hu.smooth x).1,
      (TwoDisk.derivatives hu.smooth x).2]
    exact hu.sol x
  exact ⟨w,he,hsat,SingleControl.Interior.of_saturation dom
    (fun _ => ⟨_,hsm,hc,ht'.trans (hu.inside.trans hi),hd,he⟩) hsat⟩

/-- Theorem 5.3, bounded domains. The realization of the prescribed
field is locally saturating and gives the stated scalar control. -/
theorem theorem_5_3_i (dom : Domain Ω Γ) (hi : O ⊆ Ω)
    (h : ClosedArrangement O m n b R L κ η A M C) :
    ∃ w : X Ω, ⇑(val Ω w) =ᵐ[volume.restrict Ω] vectorEquiv ∘ (A+M+C) ∧
      LocallySaturating dom {w} ∧ SingleControl.Interior.Controls Ω (val Ω w) := by
  obtain ⟨b',_,g⟩ := h.toArrangement
  have g' : Arrangement Ω m n b' R L κ η A M C :=
    {g with inside := g.inside.trans hi, outer := g.outer.mono hi}
  apply wall_control dom hi h.whole
  intro E hc hr hw
  exact ⟨χ n,R/4,C,by linarith [h.geo.radius],g'.chart,g'.small,g'.nonzero,g'.third,
    g'.translations (wall_rotates hc hr) hw⟩

theorem remark_5_4_i (dom : Domain Ω Γ) (hi : O ⊆ Ω)
    (h : ClosedArrangement O m n b R L κ η A M C) {s₁ s₂ s₃ : ℝ} (hs : s₁*s₂*s₃ ≠ 0) :
    ∃ w : X Ω, ⇑(val Ω w) =ᵐ[volume.restrict Ω] vectorEquiv ∘ (s₁ • A+s₂ • M+s₃ • C) ∧
      LocallySaturating dom {w} ∧ SingleControl.Interior.Controls Ω (val Ω w) :=
  theorem_5_3_i dom hi (h.scale hs)

/-- Relocate the whole arrangement while leaving the fluid domain fixed. -/
theorem Arrangement.shifted {z : Plane} {D : ℝ}
    (h : Arrangement (disk 0 D) m n b R L κ η A M C)
    (hi : disk z D ⊆ O) (hr : Rotates O E)
    (hw : moveChart z (A+M+C) ∈ E) :
    ∀ x ∈ disk (z+χ n) (3*(R/4)), relocate (z+χ n) x (moveChart z C) - moveChart z C ∈ E := by
  intro x hx
  have he : moveChart z (relocate (χ n) (x-z) C - C) ∈ E :=
    h.translations (rotates_in_chart hr hi) hw _ (in_translated_disk.mp hx)
  have h₀ : moveChart z (relocate (χ n) (x-z) C) = relocate (z+χ n) x (moveChart z C) := by
    funext y
    change C (y-z+(χ n-(x-z))) = C (y+(z+χ n-x)-z)
    congr 1
    abel
  rwa [map_sub,h₀] at he

theorem shifted_wall (dom : Domain Ω Γ) {z : Plane} {D : ℝ}
    (h : ClosedArrangement (disk 0 D) m n b R L κ η A M C) (hi : disk z D ⊆ Ω) :
    ∃ w : X Ω, ⇑(val Ω w) =ᵐ[volume.restrict Ω] vectorEquiv ∘ moveChart z (A+M+C) ∧
      LocallySaturating dom {w} ∧ SingleControl.Interior.Controls Ω (val Ω w) := by
  obtain ⟨_,_,g⟩ := h.toArrangement
  have hu : Supported (disk z D) (moveChart z (A+M+C)) := by
    simpa using move_inside h.whole z
  apply wall_control dom hi hu
  intro E hc hr hw
  exact ⟨z+χ n,R/4,moveChart z C,by linarith [h.geo.radius],
    move_disk g.chart hi,move_inside g.small z,move_ne_zero g.nonzero z,
    move_steady g.third z,g.shifted hi (wall_rotates hc hr) hw⟩

end SingleControl.Disk
