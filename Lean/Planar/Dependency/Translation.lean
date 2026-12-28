module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Rule
public import Planar.TwoDisk.Transport

/-!
# Translation of the chart in the rotation rule

The two-disk criterion uses coordinates based at the outer centre.
Pulling the rotation rule back to those coordinates leaves the physical
domain and the velocity space on it unchanged.
-/
@[expose] public noncomputable section
namespace Planar.Dependency
open Set Filter LocalizedBoundary.Spatial Planar.Interior Planar.Interior.Shifts Planar.Interior.TwoDisk
open scoped ComplexConjugate
set_option maxHeartbeats 1100000
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm

def moveChart (z : Plane) : (Plane → Plane) →ₗ[ℝ] (Plane → Plane) where
  toFun u x := u (x-z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {z w : Plane} {O : Set Plane} {u v : Plane → Plane} {R r a : ℝ} {q : ℂ}

theorem in_translated_disk {x : Plane} :
    x ∈ disk (z+w) r ↔ x-z ∈ disk w r := by
  simp only [disk,mem_ofPred_eq,sub_add_eq_sub_sub]

theorem move_inside (h : Supported (disk w r) u) (z : Plane) :
    Supported (disk (z+w) r) (moveChart z u) := by
  have he : moveChart z u = relocate w (z+w) u := by
    funext x
    change u (x-z) = u (x+(w-(z+w)))
    congr 1
    abel
  rw [he]
  exact h.relocate _

theorem move_steady (h : Steady u) (z : Plane) : Steady (moveChart z u) := by
  have he : moveChart z u = relocate 0 z u := by
    funext x
    change u (x-z) = u (x+(0-z))
    simp [sub_eq_add_neg]
  rw [he]
  exact h.relocate _ _

theorem move_rotate (z : Plane) (q α : ℂ) (v : Plane → Plane) :
    moveChart z (rotate q α v) = rotate (ℭ z + q) α (moveChart z v) := by
  funext x
  change rotate q α v (x-z) = _
  rw [rotate,rotate]
  change spin α (v (pivot q (conj α) (x-z))) = spin α (v (pivot (ℭ z + q) (conj α) x-z))
  congr 2
  simp only [pivot,map_add,ContinuousLinearEquiv.apply_symm_apply,sub_add_eq_sub_sub]
  abel

theorem move_separates (h : Separates v q) (z : Plane) :
    Separates (moveChart z v) (ℭ z + q) := by
  obtain ⟨α,ha,hd⟩ := h
  refine ⟨α,ha,?_⟩
  rw [← move_rotate]
  have hh (f : Plane → Plane) {x : Plane} (hx : x ∈ tsupport (moveChart z f)) :
      x-z ∈ tsupport f :=
    tsupport_comp_subset_preimage f (continuous_id.sub continuous_const) hx
  exact Set.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp hd (hh _ hx) (hh _ hy)

/-- Corollary 4.5 acts in the translated chart at an arbitrary centre. -/
theorem rotates_in_chart {E : Submodule ℝ (Plane → Plane)} (hr : Rotates O E)
    (hi : disk z R ⊆ O) : Rotates (disk 0 R) (E.comap (moveChart z)) := by
  intro u v q r a hu hsu h ht hc ha hv hsv hd he α hα
  have hq : χ (ℭ z + q) = z + χ q := by rw [map_add,ContinuousLinearEquiv.apply_symm_apply]
  have hsub : disk (χ (ℭ z + q)) r ⊆ O := by
    rw [hq]
    intro x hx
    have hm := ht (in_translated_disk.mp hx)
    apply hi
    simpa [disk] using hm
  have hc' : Core (moveChart z u) (ℭ z + q) r a := by
    intro x hx
    rw [hq] at hx
    change u (x-z) = a • Passage.J (x-χ (ℭ z+q))
    rw [hq,sub_add_eq_sub_sub]
    exact hc (in_translated_disk.mp hx)
  have hu' : Supported O (moveChart z u) :=
    (move_inside hu z).mono (by rw [add_zero]; exact hi)
  have hv' : Supported (disk (χ (ℭ z + q)) r) (moveChart z v) := by
    rw [hq]
    exact move_inside hv z
  change moveChart z (u+v) ∈ E at he
  rw [map_add] at he
  change moveChart z (u+rotate q α v) ∈ E
  rw [map_add,move_rotate]
  exact hr hu' (move_steady hsu z) h hsub hc' ha hv' (move_steady hsv z)
    (move_separates hd z) he hα

end Planar.Dependency
