module
public import SingleControl.JointWallStarted

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Compact incoming velocities for bounded initial velocities and body forces -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


open scoped InnerProductSpace
variable {ν : ℝ} {A : K → ℝ → ℝ}


variable {P : Set (Data Ω T)} {D : Set (H Ω × (ℝ → H Ω))}


variable {R S : ℝ}

/-- Bounded energy data. The compactness requirement on the force
only concerns its restriction to the last time interval. -/
def BoundedData (T : ℝ) (D : Set (H Ω × (ℝ → H Ω))) :=
  ∃ R S : ℝ, ∀ r ∈ D, r.1 ∈ Solenoidal Ω ∧ MemLp r.2 2 (time T) ∧
    ‖r.1‖^2 ≤ R ∧ Reset.cost r.2 0 T ≤ S

def CompactTail (a d : ℝ) (D : Set (H Ω × (ℝ → H Ω))) :=
  ∃ Q : Set (Drive Ω d), IsCompact Q ∧
    ∀ r ∈ D, ∃ f ∈ Q, ⇑f =ᵐ[time d] (fun t => r.2 (a+t))

theorem bounded_recover (dom : Domain Ω Γ) (R : ℝ) :
    ∃ C : Set (Solenoidal Ω), IsCompact C ∧ ∀ q, ‖q‖^2 ≤ R → recover dom q ∈ C := by
  obtain ⟨C,hC,h⟩ := dom.compact_velocity.image_closedBall_subset_compact (Real.sqrt R)
  refine ⟨_,(isClosed_solenoidal Ω).isClosedEmbedding_subtypeVal.isCompact_preimage hC,?_⟩
  intro q hq
  have hn : q ∈ Metric.closedBall 0 (Real.sqrt R) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le hq
  exact h (mem_image_of_mem _ hn)

theorem bounded_delay (dom : Domain Ω Γ) (ha : 0 < a) (hd : 0 < d)
    (hf : MemLp F 2 (time (a+d))) (hx : ‖x.val‖^2 ≤ R) (hF : Reset.cost F 0 (a+d) ≤ S)
    (hg : Gap 1 a F x q) :
    ‖q‖^2 ≤ (R + curlConstant dom ^ 2 * S)/a + S := by
  have ht := le_add_of_nonneg_right (a := a) hd.le
  have hf' := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right ht))
  have hc := (cost_mono (Ioo_subset_Ioo_right ht) hf).trans hF
  obtain ⟨p,v,hv,rfl⟩ := hg
  have h := delayed_bound dom zero_lt_one ha hf' p v hv
  simp only [inv_one,one_mul,div_one] at h
  exact h.trans (add_le_add (div_le_div_of_nonneg_right
    (add_le_add hx (mul_le_mul_of_nonneg_left hc (sq_nonneg _))) ha.le) hc)

theorem bounded_starts (dom : Domain Ω Γ) (ha : 0 < a) (hd : 0 < d) (R S : ℝ) :
    ∃ C : Set (Solenoidal Ω), IsCompact C ∧ ∀ (x : Solenoidal Ω) (F : ℝ → H Ω),
      MemLp F 2 (time (a+d)) → ‖x.val‖^2 ≤ R → Reset.cost F 0 (a+d) ≤ S →
      ∃ q, Gap 1 a F x q ∧ recover dom q ∈ C := by
  obtain ⟨C,hC,h⟩ := bounded_recover dom ((R + curlConstant dom ^ 2 * S)/a + S)
  refine ⟨C,hC,?_⟩
  intro x F hf h₀ hF
  have ht := le_add_of_nonneg_right (a := a) hd.le
  have hi := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right ht))
  obtain ⟨q,hg⟩ := gap_exists dom zero_lt_one ha hi x
  exact ⟨q,hg,h q (bounded_delay dom ha hd hf h₀ hF hg)⟩

theorem compact_starts (dom : Domain Ω Γ) (ha : 0 < a) (hd : 0 < d)
    (hb : BoundedData (a+d) D) (ht : CompactTail a d D) :
    ∃ P : Set (Data Ω d), IsCompact P ∧ Starts dom a P D := by
  obtain ⟨R,S,hb⟩ := hb
  obtain ⟨C,hC,h⟩ := bounded_starts dom ha hd R S
  obtain ⟨Q,hQ,hq⟩ := ht
  refine ⟨_,hC.prod hQ,?_⟩
  intro r hr
  obtain ⟨hx,hf,h₀,hF⟩ := hb r hr
  obtain ⟨f,hf',he⟩ := hq r hr
  let x : Solenoidal Ω := ⟨r.1,hx⟩
  obtain ⟨q,hg,hm⟩ := h x r.2 hf h₀ hF
  exact ⟨x,rfl,hf,q,hg,(recover dom q,f),⟨hm,hf'⟩,rfl,he⟩

end SingleControl.JointWall
