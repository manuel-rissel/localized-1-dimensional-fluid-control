module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.SmoothReturn.Partial

/-! # Agreement with the continuous evolution on the Hilbert space -/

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

theorem vanishing {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc s S, ‖(Y.q t).2.2.1 ((R.term n).atTime dom t)‖ < ε := by
  obtain ⟨b,hb,h⟩ := R.summable_bound 0
  obtain ⟨C,hC,hc⟩ := value_estimate dom
  have hu : Continuous (fun t => ‖(Y.q t).2.2.1‖) := Y.cont.snd.snd.fst.norm
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := s) (b := S)).exists_bound_of_continuousOn hu.continuousOn
  have h₀ : Tendsto (fun n => B * (C*b n)) atTop (𝓝 0) := by
    simpa using (hb.tendsto_atTop_zero.const_mul C).const_mul B
  filter_upwards [h₀.eventually (gt_mem_nhds hε)] with n hn
  intro t ht
  refine lt_of_le_of_lt (((Y.q t).2.2.1.le_opNorm _).trans ?_) hn
  exact mul_le_mul (by simpa using hB _ ht) (hc ((R.term n).slice t).continuous
    (fun x => (h n t ht x).value)) (norm_nonneg _) (le_trans (norm_nonneg _) (hB _ ht))

theorem response_limit {v z : X Ω} (hv : value dom R.smooth.continuous = curl Ω v)
    (hz : value dom (R.total_smooth (right_mem_Icc.mpr R.hs.2)).continuous = curl Ω z) :
    Response dom Y s S v z := by
  intro ε hε
  have hS := right_mem_Icc.mpr R.hs.2
  have h := (R.total_hasSum hS).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  rw [hz] at h
  obtain ⟨n,hn,h'⟩ := ((R.vanishing hε).and (Metric.tendsto_nhds.mp h ε hε)).exists
  obtain ⟨V,hV⟩ := R.partial_motion n
  refine ⟨V,fun t ht => ⟨(hV t ht).1,?_⟩,?_,?_⟩
  · rw [(hV t ht).2.2,norm_neg]
    exact hn t ht
  · rw [(hV _ (left_mem_Icc.mpr R.hs.2)).2.1,R.starts,hv,dist_self]
    exact hε.le
  · rw [(hV S hS).2.1]
    exact h'.le

end Run

/-- The bounded linear evolution defined by the response graph sends smooth
compactly supported curls to smooth compactly supported curls. -/
theorem preserves_tests (hd : WallEvolution.Driven dom Y W S) (hs : s ∈ Icc 0 S)
    {v : X Ω} (hv : curl Ω v ∈ TestSpace Ω) :
    curl Ω (WallEvolution.evolution hd.rich hs v) ∈ TestSpace Ω := by
  obtain ⟨f,hf,hc,hi,he⟩ := hv
  obtain ⟨R,rfl⟩ := make_run hd hs hf hc hi
  have ht := right_mem_Icc.mpr hs.2
  have hR := R.total_smooth ht
  let u := value dom hR.continuous
  let z := reconstruction dom.curl_bijective u
  have hz : u = curl Ω z := (curl_reconstruction _ _).symm
  have hr : Response dom Y s S v z :=
    R.response_limit (Lp.ext ((value_ae dom R.smooth.continuous).trans he)) hz
  rw [(WallEvolution.graph hd.rich hs).mp hr,← hz]
  exact (test dom hR ((R.total_support ht).trans R.interior)).property

end Planar.Interior.SmoothReturn
