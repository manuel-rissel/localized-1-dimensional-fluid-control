module
public import SingleControl.ReturnPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Zero-trace return in the nonlinear drift -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket
open scoped Topology ContDiff
variable {K K' Ω Γ A : Set Plane} {u v : Plane → ℝ}
    {σ R : ℝ}
local notation "μ" => volume.restrict Ω

variable [pa : GatePair] {c : Chart Ω Γ} {w : HarmonicLifts c} {l : TraceLifts w}
    {ν : ℝ}
open Cut in
theorem return_bulk (l : TraceLifts w) (hν : 0 < ν) (B : ℝ) :
    ∃ C : ℝ, ∀ {L b δ : ℝ} {F : ℝ → H Ω} {x : X Ω} (s : Segment l ν L b δ F x),
      s.graphBound → 0 < δ → δ ≤ 1 → 0 ≤ b-δ*1 → MemLp F 2 (volume.restrict (Icc 0 b)) →
      ‖curl Ω x‖^2 + tail ν b δ F ≤ B →
      ∃ D z G, WeakDirichlet ν b 1 δ F D z G ∧ z 0 = curl Ω x ∧ s.z b = z 1 ∧
        Cut.Tracks D (-(Pulse.firstFlow w).Z) L δ C := by
  obtain ⟨C,hC⟩ := drift_uniform l hν B
  refine ⟨C,?_⟩
  intro L b δ F x s hg hδ hδ' hb hf hB
  have hforce := fastTime_memLp hδ zero_le_one hb le_rfl hf
  obtain ⟨G,hm,he⟩ := hg
  obtain ⟨M,hM,hE⟩ := l.motion_multiplier (Cut.signal_smooth L b δ).continuous
    (continuous_zero : Continuous (0 : ℝ → ℝ)) hm he
  obtain ⟨D,hD,hd⟩ := drift_pullback s hδ zero_lt_one M hM hE
  have sol := w.mean.dom.drift_solution hν zero_lt_one hδ F hforce D hD (hd.mono fun _ ht => ht.1)
  obtain ⟨z,Z,hz,h₀⟩ := sol (curl Ω x)
  have hmult : Multiplier s D := hd.mono fun _ ht => ht.2
  have hg : s.graphBound := ⟨G,hm,he⟩
  have ht := hC s hg hδ hδ' hb hf hmult hz h₀ hB
  have heq : s.z b = z 1 := by
    have heq := bulk_eq s hg hν hδ hb hf hmult hz h₀ 1 (right_mem_Icc.mpr zero_le_one)
    rwa [fastTime,sub_add_cancel] at heq
  exact ⟨D,z,Z,hz,h₀,heq,ht⟩


variable {Y : Extension.Flow (closure Ω) u}

def Aligns (l : TraceLifts w) (Y : Extension.Flow (closure Ω) u) : Prop :=
  ∀ᵐ y ∂μ, vector (Y.Z y) = l.velocity.first.val 0 y

theorem Aligns.replace {D : Drift Ω} {δ C : ℝ}
    (hy : Aligns l Y) (h : Cut.Tracks D (-(Pulse.firstFlow w).Z) σ δ C) :
    Cut.Tracks D (-Y.Z) σ δ C := by
  obtain ⟨e,⟨he,ht⟩,hb⟩ := h
  refine ⟨e,⟨he,?_⟩,hb⟩
  filter_upwards [ht] with t h
  obtain ⟨hp,U,hU,hu⟩ := h
  refine ⟨hp,U,hU,?_⟩
  filter_upwards [hu,hy,l.first_ae,ae_restrict_mem w.mean.dom.isOpen.measurableSet]
    with y hy' hv h₁ hyΩ
  have heq : Y.Z y = (Pulse.firstFlow w).Z y := by
    apply vectorEquiv.injective
    rw [vectorEquiv_apply,vectorEquiv_apply,hv,h₁,(Pulse.firstFlow w).agree _ (subset_closure hyΩ)]
  rw [Cut.speed,Pi.neg_apply,heq]
  exact hy'

end SingleControl.Reversal
