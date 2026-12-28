module

public import SingleControl.PulseDirection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Passive moments on the entire ordinary mesh

For each ordinary cell the finite sum of the physical Cartesian packet
pairings has an error smaller than ε times its length. The estimate holds
simultaneously for all cells, all mesh origins and all classical packets
with the stated data. Identity transport is used at the ends of the slots.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

variable {L δ : ℝ} {m : ℕ} {A E : Set Plane} {f : Frame L} {Y : Plane → Plane}
  {φ : Fin m → ℝ → ℝ} {ξ : Plane → ℝ} {d : ListData m}

/-- Classical solvability with zero initial data for each radius and
profile. For this input alone the end time is fixed to zero. -/
def Solvable (f : Frame L) (A : Set Plane) (Y : Plane → Plane) (d : ListData m)
    (φ : Fin m → ℝ → ℝ) (δ : ℝ) :=
  ∀ j : Fin m, ∀ ρ ∈ Ioo 0 δ, ∃ u : Flow,
    ClassicalFlow A (d.A j • Y) (d.shape j) 0 ρ u ∧
    BoundaryData f u (d.A j • φ j) (d.shape j) 0 ρ

lemma Solvable.family (h : Solvable f A Y d φ δ) :
    ∃ w : Fin m → ℝ → Flow, ∀ j : Fin m, ∀ ρ ∈ Ioo 0 δ,
      ClassicalFlow A (d.A j • Y) (d.shape j) 0 ρ (w j ρ) ∧
      BoundaryData f (w j ρ) (d.A j • φ j) (d.shape j) 0 ρ := by
  classical
  let w := fun j ρ => if hρ : ρ ∈ Ioo 0 δ then (h j ρ hρ).choose else (0 : Flow)
  refine ⟨w,fun j ρ hρ => ?_⟩
  simpa only [w,dite_eq_left hρ] using (h j ρ hρ).choose_spec

def moments (d : ListData m) {n : ℕ} (x h : ℝ) (hh : 0 < h) (i : Fin n)
    (A : Set Plane) (u : Fin m → Flow) (ξ : Plane → ℝ) : ℝ :=
  ∑ j, ∫ y in interior A, u j (d.slots x h hh (i,j)).stop y * ξ y

namespace Tube
variable (T : Tube f A E δ)
include T

theorem cell_estimate (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) (hper : ∀ j, Function.Periodic (φ j) L)
    (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) (hwξ : ∀ x ∈ frontier A, ξ x = 0)
    (hs : Solvable f A Y d φ δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ hh : 0 < h, ∀ n : ℕ, ∀ i : Fin n, ∀ x : ℝ,
      (∃ u : Fin m → Flow, ∀ j, ForSlot f A Y (φ j) (d.slots x h hh (i,j)) (u j)) ∧
      (∀ u : Fin m → Flow, (∀ j, ForSlot f A Y (φ j) (d.slots x h hh (i,j)) (u j)) →
      |moments d x h hh i A u ξ + h * d.averaged (response f Y d φ ξ) x h i| < ε*h) := by
  obtain ⟨w,hw⟩ := hs.family
  let P := fun j ρ => ∫ x in interior A, w j ρ 0 x * ξ x
  have hp : ∀ j, Tendsto (fun ρ => P j ρ / ρ) (𝓝[>] 0)
      (𝓝 (-response f Y d φ ξ j)) := by
    intro j
    have hv := f.profiles hY (hφ j) (hper j) (d.valid j) (d.A j)
    have he := T.pairing (w j) (fun _ => 0) hv (contDiff_const.smul hY) hξ hwξ
      (fun ρ hρ => (hw j ρ hρ).1) (fun ρ hρ => (hw j ρ hρ).2)
    simpa only [P,response,direction,Frame.scale_flux,Pi.smul_apply,smul_eq_mul] using! he
  have lim : Tendsto (fun h : ℝ => h*(d.G+1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).mul_const (d.G+1)
      |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [d.cell_pairing _ P hp hε,lim.eventually (gt_mem_nhds T.depth),
    Ioo_mem_nhdsGT zero_lt_one] with h hh' hδ h₁
  intro hh n i x
  have hr (j : Fin m) : (d.slots x h hh (i,j)).r ∈ Ioo 0 δ :=
    ⟨(d.slots x h hh (i,j)).pos,((d.radius_bounds x hh h₁.2.le (i,j)).2).trans_lt hδ⟩
  constructor
  · refine ⟨fun j => shift (w j (d.slots x h hh (i,j)).r) (d.slots x h hh (i,j)).stop,?_⟩
    intro j
    obtain ⟨h,hw'⟩ := hw j _ (hr j)
    exact ⟨h.translate _,hw'.translate _⟩
  · intro u hu
    have he : moments d x h hh i A u ξ = ∑ j, P j (d.slots x h hh (i,j)).r := by
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨h,hw'⟩ := hw j _ (hr j)
      exact T.end_eq (hu j).1 h (hu j).2 hw' ξ
    rw [he]
    exact hh' hh n i x

end Tube
end SingleControl.Pulse.Cartesian
