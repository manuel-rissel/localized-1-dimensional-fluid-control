module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Multiple.Universal
public import Planar.InteriorProof.SeedComparison

/-! # Realizing a finite program of impulses and free evolutions -/

@[expose] public noncomputable section
namespace Planar.Interior.Multiple
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : C(K,X Ω)} {α : K → ι → ℝ → ℝ}
set_option maxHeartbeats 1500000

open Seed (Program ProgramComparison smoothCurl smoothCurl_dense)

variable [CompactSpace K] {b : ℝ} {U V : C(K,X Ω)} {z : X Ω}

theorem realize (dom : Domain Ω Γ) (hν : 0 < ν) (hb : 0 < b)
    (hf : MemLp F 2 τ) (hu : U ∈ closure (family K ν b y F w))
    (p : Program ν F (universal w) b U T V) : V ∈ closure (family K ν T y F w) := by
  induction p with
  | refl => exact hu
  | jump p hz A ih =>
    exact universal_le hν (hb.trans_le p.le) y hf hz _ (ih hf hu) A
  | free p h ha ih =>
    exact advance_closure dom hν (hb.trans_le p.le) h hf
      (ih (hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right h.le))) hu) ha

/-- First approximate the incoming family by a fixed finite combination,
then choose the short program, then realize its finitely many jumps.
No estimate uniform in the number of jumps is required of the controls. -/
theorem universal_of_comparison (dom : Domain Ω Γ) (hc : ProgramComparison (universal w) z) :
    z ∈ universal w := by
  intro ν T hν hT F hf K _ _ y
  apply of_jump
  intro U hU A ε hε
  obtain ⟨C,hC,he⟩ := hc ν T hν hT F hf K A
  let δ := ε / (2*C+3)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδε : (2*C+3)*δ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨s,a,hs⟩ := ControlFoundations.Families.finite_combination_approximation _ (smoothCurl_dense dom) U δ hδ
  let L := ∑ v : s, a v • ContinuousMap.const K ((v : smoothCurl Ω) : X Ω)
  have hl : dist L U < δ := hs
  obtain ⟨J,_,hj⟩ := earlier dom hν hT hf hU
  obtain ⟨b,hp,⟨V,hV,_,hv⟩,hb⟩ := ((he L ⟨s,a,rfl⟩ δ hδ).and
    ((hj δ hδ).and ((eventually_gt_nhds hT).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨W,p,hw⟩ := hp V
  have hw' := realize dom hν hb hf (subset_closure hV) p
  obtain ⟨W',hw'',he'⟩ := Metric.mem_closure_iff.mp hw' δ hδ
  refine ⟨W',hw'',?_⟩
  let Z := A • ContinuousMap.const K z
  have hvl : dist V L < δ+δ := by
    rw [dist_comm] at hl
    exact (dist_triangle _ U _).trans_lt (add_lt_add hv hl)
  calc
    dist (U + Z) W' ≤ dist (U + Z) (L + Z) + dist (L + Z) W' := dist_triangle _ _ _
    _ ≤ dist U L + (dist (L + Z) W + dist W W') := by
      rw [dist_add_right]
      exact add_le_add le_rfl (dist_triangle _ _ _)
    _ < δ + ((C * (δ+δ) + δ) + δ) := by
      rw [dist_comm] at hl
      exact add_lt_add hl (add_lt_add
        (hw.trans_lt (by gcongr)) he')
    _ = ε := by linarith

end Planar.Interior.Multiple
