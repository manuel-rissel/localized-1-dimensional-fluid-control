module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.SeedProgram

/-! # Compact approximation and the final limit in Proposition 4.3 -/
@[expose] public noncomputable section
namespace Planar.Interior.Seed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
set_option maxHeartbeats 1600000

variable {K : Type} [MetricSpace K] [CompactSpace K] {w z : X Ω}

/-- Velocities reconstructed from smooth compactly supported curls. -/
def smoothCurl (Ω : Set Plane) : Set (X Ω) := {u | curl Ω u ∈ TestSpace Ω}

theorem smoothCurl_dense (dom : Domain Ω Γ) : Dense (smoothCurl Ω) := by
  intro u
  let R := reconstruction dom.curl_bijective
  have h : R (curl Ω u) ∈ closure (smoothCurl Ω) :=
    closure_minimal (s := range (TestSpace Ω).subtypeL)
      (t := R ⁻¹' closure (smoothCurl Ω))
      (fun v hv => subset_closure (show curl Ω (R v) ∈ TestSpace Ω by
        rw [curl_reconstruction]; obtain ⟨v,rfl⟩ := hv; exact v.property))
      (isClosed_closure.preimage R.continuous) (testSpace_dense dom.isOpen (curl Ω u))
  rwa [show R (curl Ω u) = u from reconstruction_curl _ _] at h

def FiniteCurls (L : C(K,X Ω)) : Prop :=
  ∃ s : Finset (smoothCurl Ω), ∃ a : s → C(K,ℝ),
    L = ∑ v : s, a v • ContinuousMap.const K ((v : smoothCurl Ω) : X Ω)

/-- Comparison estimate at the end of a short program. The multiplier
is fixed before choosing the finite approximation. The launch time and
program may depend on the finite approximation and the residual tolerance. -/
def ProgramComparison (E : Submodule ℝ (X Ω)) (z : X Ω) : Prop :=
  ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Icc 0 T)) →
  ∀ (K : Type) [MetricSpace K] [CompactSpace K] (A : C(K,ℝ)),
  ∃ C : ℝ, 0 < C ∧ ∀ L : C(K,X Ω), FiniteCurls L → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ b : ℝ in 𝓝[<] T, ∀ V : C(K,X Ω), ∃ W, Program ν F E b V T W ∧
    dist (L + A • ContinuousMap.const K z) W ≤ C * dist V L + ε

abbrev Comparison (w z : X Ω) : Prop := ProgramComparison (universal w) z

/-- First approximate the incoming family by a fixed finite combination,
then choose the short program, then realize its finitely many jumps.
No estimate uniform in the number of jumps is required of the controls. -/
theorem universal_of_comparison (dom : Domain Ω Γ) (hc : Comparison w z) :
    z ∈ universal w := by
  intro ν T hν hT y F hf K _ _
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
  have hw' := p.realize dom hν hb hf (subset_closure hV)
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

end Planar.Interior.Seed
