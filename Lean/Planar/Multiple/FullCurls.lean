module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Multiple.ShortPulses
public import Planar.DiskControl.Control

/-! # The two conclusions of the zero-circulation range theorem -/

@[expose] public noncomputable section
namespace Planar.Interior.Multiple
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : X Ω} {α : K → ι → ℝ → ℝ}
set_option maxHeartbeats 1500000

open WallEvolution Shifts
variable {dom : Domain Ω Γ}

/-- Remove the mean by a single fixed test. Its integral can be
normalized whenever the integral is nonzero on the test space. -/
theorem curls_full (dom : Domain Ω Γ) (hw : universal w = ⊤) :
    curls dom w = (integral dom).ker := by
  have h₁ (f : Scalar Ω) (hf : f ∈ TestSpace Ω) (h0 : integral dom f = 0) :
      f ∈ curls dom w := by
    let R := reconstruction dom.curl_bijective
    have he : curl Ω (R f) = f := curl_reconstruction _ _
    refine ⟨R f,(core dom w).le_topologicalClosure ⟨?_,?_⟩,he⟩
    · rw [hw]
      exact Submodule.mem_top
    · change curl Ω (R f) ∈ TestSpace Ω ⊓ (integral dom).ker
      rw [he]
      exact ⟨hf,h0⟩
  refine le_antisymm (curls_mean dom w) ?_
  intro f hf
  change integral dom f = 0 at hf
  have hd := testSpace_dense dom.isOpen f
  by_cases h : ∀ q ∈ TestSpace Ω, integral dom q = 0
  · apply closure_minimal _ (curls_closed dom w) hd
    rintro _ ⟨q,rfl⟩
    exact h₁ q q.property (h _ q.property)
  push Not at h
  obtain ⟨q,hq,hq'⟩ := h
  let P := fun g : Scalar Ω => g - (integral dom g / integral dom q) • q
  have hc : Continuous P := continuous_id.sub (((integral dom).continuous.div_const _).smul continuous_const)
  have he : P f = f := by simp [P,hf]
  rw [← he]
  refine closure_minimal (t := P ⁻¹' (curls dom w : Set (Scalar Ω)))
    ?_ ((curls_closed dom w).preimage hc) hd
  rintro _ ⟨g,rfl⟩
  refine h₁ (P g) ((TestSpace Ω).sub_mem g.property ((TestSpace Ω).smul_mem _ hq)) ?_
  simp only [P,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hq',sub_self]

/-- The local saturation condition uses A itself in place of the generated space. -/
def HasPatch (dom : Domain Ω Γ) (w : ι → X Ω) : Prop :=
  ∃ (z : Plane) (r : ℝ), 0 < r ∧ closure (disk z r) ⊆ Ω ∧
    LocalConvections (space dom w) (disk z r)

/-- The moment criterion for the curl range and the zero-circulation range theorem combined. The argument applies on
all the domains in the paper. The two-jump step treats the disk case. -/
theorem available_and_curl_range (h : HasPatch dom w) :
    (∀ z : X Ω, Available w z) ∧ curls dom w = (integral dom).ker := by
  obtain ⟨z,r,hr,hi,hl⟩ := h
  have hm := moment_form dom (disk_open z r) (subset_closure.trans hi)
    (disk_nonempty z hr) (disk_preconnected z r) (hl.patch (space_le dom w))
  have hw := DiskControl.every_direction dom hm
  exact ⟨fun z => available_of_universal dom (by rw [hw]; exact Submodule.mem_top),curls_full dom hw⟩

/-- The polynomial characterization of curl annihilators after the disk argument. The polynomial can always be
chosen constant. -/
theorem curl_annihilator_polynomial (h : HasPatch dom w) {ψ : Scalar Ω} (hψ : ψ ∈ (curls dom w)ᗮ) :
    ∃ p : Four, ⇑ψ =ᵐ[volume.restrict Ω] p.eval := by
  let q : Four := ⟨1,0,0,0⟩
  have he : curls dom w = (ℝ ∙ q.scalar dom)ᗮ := by
    rw [(available_and_curl_range h).2]
    ext f
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    rfl
  rw [he,Submodule.orthogonal_orthogonal,Submodule.mem_span_singleton] at hψ
  obtain ⟨a,rfl⟩ := hψ
  refine ⟨⟨a,0,0,0⟩,?_⟩
  filter_upwards [Lp.coeFn_smul a (q.scalar dom),q.coe_scalar dom] with x hx hq
  simp [hx,hq,q,Four.eval]

/-- The moment criterion for the curl range. The equality after removal of the possible
angular obstruction gives both inclusions directly. -/
theorem curl_range_moment_criterion (h : HasPatch dom w) :
    (Submodule.span ℝ (range fun p : Four => p.scalar dom))ᗮ ≤ curls dom w ∧
    curls dom w = (integral dom).ker := by
  refine ⟨?_,(available_and_curl_range h).2⟩
  rw [(available_and_curl_range h).2]
  intro f hf
  exact (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span
    ⟨(⟨1,0,0,0⟩ : Four),rfl⟩)

end Planar.Interior.Multiple
