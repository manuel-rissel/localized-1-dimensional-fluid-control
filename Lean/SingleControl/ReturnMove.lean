module
public import SingleControl.ReturnBulk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Return passage with the common normal field and bounded error -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket
open scoped Topology ContDiff
variable {K K' Ω Γ A : Set Plane} {u v : Plane → ℝ}
    {σ R : ℝ}
local notation "μ" => volume.restrict Ω

variable [pa : GatePair] {c : Chart Ω Γ} {w : HarmonicLifts c} {l : TraceLifts w}
    {ν : ℝ} {Y : Extension.Flow (closure Ω) u}

def Negative (l : TraceLifts w) (Y : Extension.Flow (closure Ω) u) (ν R : ℝ) :=
  ∀ σ : ℝ, ∀ q > 0, ∀ M ≥ 0, ∀ B : ℝ, ∀ ι > 0,
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ b ≥ δ, ∀ F : ℝ → H Ω,
      MemLp F 2 (volume.restrict (Icc 0 b)) → ∀ x : X Ω,
      (∃ s : Cut.Segment l ν σ b δ F x, s.graphBound) ∧
      (‖curl Ω x‖^2 + Cut.tail ν b δ F ≤ B → Real.sqrt (Cut.tail ν b δ F) ≤ ι →
        ∀ s : Cut.Segment l ν σ b δ F x, s.graphBound →
        ∀ A : Set Plane, (∀ y ∈ Ω, y ∈ A → ∀ t ∈ Icc (0:ℝ) 1,
          negPath Y σ y t ∈ closedBall (0:Plane) R) → ∀ β : ℝ,
          Moves Ω A (negPath Y σ) (curl Ω x) (s.z b) β M M q ι)

theorem negative (hy : Aligns l Y) (hν : 0 < ν) (hR : Ω ⊆ closedBall (0:Plane) R) :
    Negative l Y ν R := by
  intro σ q hq M hM B ι hι
  obtain ⟨L,hL,ht⟩ := return_follows Y w.mean.dom σ hR
  obtain ⟨C,hc⟩ := return_bulk l hν B
  obtain ⟨d,hd⟩ := decay_small M (half_pos hι)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,room_small ν d L hq,ht q hq C]
    with δ hδ hr he
  intro b hb F hf x
  refine ⟨Cut.segment_exists l hν σ hδ.1 hb x hf,?_⟩
  intro hB hcost s hs A hclear β
  have hb' : 0 ≤ b-δ*1 := by simpa using sub_nonneg.mpr hb
  obtain ⟨D,z,G,hz,hi,h₁,hD⟩ := hc s hs hδ.1 hδ.2.le hb' hf hB
  have h₀ : ∀ᵐ y ∂μ, |(0 : Scalar Ω) y| ≤ 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with y hy
    rw [hy]
    simp
  have hm := moves_of_path (B := β) w.mean.dom hν hδ.1 hb' hf hz hM hL hq hr hd hcost
    (A := A) (a := negPath Y σ) (V := Cut.speed (-Y.Z) σ)
    (fun y hyΩ hyA => ⟨negPath_end Y σ y,negPath_curve Y σ y,
      he D (hy.replace hD) y (hclear y hyΩ hyA)⟩) h₀
    (h₀.mono fun _ h _ => h.trans (half_pos hι).le)
  rwa [hi,← h₁,add_zero,add_zero] at hm

end SingleControl.Reversal
