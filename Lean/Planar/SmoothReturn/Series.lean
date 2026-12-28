module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.SmoothReturn.Iteration
public import Planar.SmoothReturn.Majorant

/-! # Smoothness of the convergent series in the space variables -/

@[expose] public noncomputable section
namespace Planar.Interior.SmoothReturn
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage Shifts
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
local notation "μΩ" => volume.restrict Ω
variable {r t s S : ℝ} {x y z : Plane} {ρ g f : Plane → ℝ} {u v : Plane → Plane}
  {D A B : Set Plane} {dom : Domain Ω Γ}

variable {w ξ : ℝ → Plane → ℝ} {U : ℝ → Plane → Plane}
  {n : ℕ} {a b C : ℝ}

open SmoothFlow
variable {Z : VectorField (ℝ × Plane)} {Y : Motion Ω} {W : Data Ω}

namespace Run
variable (R : Run dom Y s S)

/-- Uniform summability, including all spatial derivatives, on the time slab. -/
theorem summable_bound (k : ℕ) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ n, ∀ t ∈ Icc s S, ∀ x,
      Through k ((R.term n).f t) x (b n) := by
  obtain ⟨M,hM,hm⟩ := R.base_bound k
  obtain ⟨C,hC,hc⟩ := R.step_bound k
  have h (n : ℕ) : ∀ t ∈ Icc s S, ∀ x,
      Through k ((R.term n).f t) x (majorant M C n (t-s)) := by
    induction n with
    | zero => simpa [majorant] using hm
    | succ n ih =>
      intro t ht x
      rw [← majorant_succ]
      refine hc n t ht (fun r => majorant M C n (r-s)) ?_ ?_ x
      · unfold majorant
        fun_prop
      · exact fun r hr => ih r ⟨hr.1,hr.2.trans ht.2⟩
  exact ⟨_,majorant_summable M C (S-s),fun n t ht x => (h n t ht x).mono
    (majorant_le hM hC n (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 s))⟩

def total (t : ℝ) (x : Plane) := ∑' n : ℕ, (R.term n).f t x

theorem total_smooth (ht : t ∈ Icc s S) : ContDiff ℝ ∞ (R.total t) := by
  choose b hb h using R.summable_bound
  exact contDiff_tsum (f := fun n => (R.term n).f t) (fun n => (R.term n).slice t)
    (v := b) (fun k _ => hb k) (fun k n x _ => h k n t ht x k le_rfl)

theorem total_support (ht : t ∈ Icc s S) : tsupport (R.total t) ⊆ R.K := by
  apply closure_minimal _ R.region.isClosed
  intro x hx
  by_contra h
  apply hx
  have hh (n : ℕ) : (R.term n).f t x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun he => h (R.support n ht he))
  simp [total,hh]

end Run

namespace Run

variable (R : Run dom Y s S)

/-- The same series in the Hilbert space of vorticities. -/
theorem total_hasSum (ht : t ∈ Icc s S) :
    HasSum (fun n => (R.term n).atTime dom t) (value dom (R.total_smooth ht).continuous) := by
  let _ : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp dom.bounded.isCompact_closure
  let F (n : ℕ) : C(↥(closure Ω),ℝ) :=
    ⟨fun x => (R.term n).f t x, (R.term n).slice t |>.continuous.comp continuous_subtype_val⟩
  obtain ⟨b,hb,h⟩ := R.summable_bound 0
  have hs' : Summable F := Summable.of_norm_bounded hb (fun n =>
    ((F n).norm_le (h n t ht 0).nonneg).mpr (fun x => (h n t ht x).value))
  have he : (∑' n, F n) = (⟨fun x => R.total t x,(R.total_smooth ht).continuous.comp
      continuous_subtype_val⟩ : C(↥(closure Ω),ℝ)) := by
    ext x
    exact (ContinuousMap.evalCLM ℝ (M := ℝ) x).map_tsum hs'
  have hh := (restrictCLM dom).hasSum hs'.hasSum
  rw [he,restricted dom (R.total_smooth ht).continuous] at hh
  have hv (n : ℕ) : restrictCLM dom (F n) = (R.term n).atTime dom t :=
    restricted dom ((R.term n).slice t).continuous
  simp_rw [hv] at hh
  exact hh

end Run

end Planar.Interior.SmoothReturn
