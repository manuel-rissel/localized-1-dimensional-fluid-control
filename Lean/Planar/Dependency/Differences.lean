module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Dependency.Translation
public import Planar.TwoDisk.Differences

/-! # The translated two-disk construction in fixed physical coordinates -/
@[expose] public noncomputable section
namespace Planar.Dependency
open Set Filter LocalizedBoundary.Spatial Planar.Interior Planar.Interior.Shifts Planar.Interior.TwoDisk
set_option maxHeartbeats 1100000
local notation "χ" => Complex.equivRealProdCLM

variable {z w : Plane} {O : Set Plane} {A M C : Plane → Plane}
  {m n : ℂ} {b R L κ η d : ℝ}

theorem move_ne_zero (h : C ≠ 0) (z : Plane) : moveChart z C ≠ 0 := by
  intro hh
  apply h
  funext x
  have h₀ : C (x+z-z) = 0 := congrFun hh (x+z)
  rwa [add_sub_cancel_right] at h₀

theorem move_disk {s : ℝ} (h : disk w s ⊆ disk 0 d) (hi : disk z d ⊆ O) :
    disk (z+w) s ⊆ O := by
  intro x hx
  have hm := h (in_translated_disk.mp hx)
  apply hi
  simpa [disk] using hm

private theorem move_disjoint {s : ℝ} (h : Disjoint (tsupport C) (disk w s)) (z : Plane) :
    Disjoint (tsupport (moveChart z C)) (disk (z+w) s) := by
  refine Set.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp h ?_ (in_translated_disk.mp hy)
  exact tsupport_comp_subset_preimage C (continuous_id.sub continuous_const) hx

private theorem move_difference {E : Submodule ℝ (Plane → Plane)} {s : ℝ}
    (h : ∀ x ∈ disk w s, relocate (χ n) x C - C ∈ E.comap (moveChart z)) :
    ∀ x ∈ disk (z+w) s, relocate (z+χ n) x (moveChart z C) - moveChart z C ∈ E := by
  intro x hx
  have he : moveChart z (relocate (χ n) (x-z) C - C) ∈ E := h _ (in_translated_disk.mp hx)
  have h₀ : moveChart z (relocate (χ n) (x-z) C) = relocate (z+χ n) x (moveChart z C) := by
    funext y
    change C (y-z+(χ n-(x-z))) = C (y+(z+χ n-x)-z)
    congr 1
    abel
  rwa [map_sub,h₀] at he

/-- The translation argument for any location z of the outer centre, with the same
radii and relative centres. The submodule lives in physical coordinates. -/
theorem translated_differences {E : Submodule ℝ (Plane → Plane)}
    (h : Setup (disk 0 d) m n b R L κ η A M C)
    (hi : disk z d ⊆ O) (hr : Rotates O E)
    (hw : moveChart z (A+M+C) ∈ E) :
    ∃ y : Plane, disk y (4*(R/8)) ⊆ O ∧
      Disjoint (tsupport (moveChart z C)) (disk y (4*(R/8))) ∧
      ∀ x ∈ disk y (3*(R/8)), relocate (z+χ n) x (moveChart z C) - moveChart z C ∈ E := by
  obtain ⟨w,hD,hd,ht⟩ := h.seed_translation_differences (rotates_in_chart hr hi) hw
  exact ⟨z+w,move_disk (hD.trans h.inside) hi,move_disjoint hd z,move_difference ht⟩

end Planar.Dependency
