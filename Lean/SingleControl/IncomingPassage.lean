module
public import SingleControl.IncomingBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The forward viscous segment produces an admissible coupled passage -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {b ν σ δ r : ℝ} {F : ℝ → H Ω} {x : X Ω}

variable [pa : GatePair] {c : Chart Ω Γ} {w : HarmonicLifts c} {l : TraceLifts w}
  {D : Drift Ω} {z : ℝ → Scalar Ω} {G : ℝ → H Ω}


variable {m : Plane → ℝ} {Y : Extension.Flow (closure Ω) m}

theorem produces (hy : Realizes l r Y) (hν : 0 < ν) (hσ : 0 < σ) (B : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ {b : ℝ} {F : ℝ → H Ω} {x : X Ω}
      (s : Forward l ν r σ b δ F x),
      s.graphBound → 0 ≤ b-δ*1 → MemLp F 2 (volume.restrict (Icc 0 b)) →
      ‖curl Ω x‖^2 + Cut.tail ν b δ F ≤ B →
      ∃ (D : Drift Ω) (z : ℝ → Scalar Ω) (G : ℝ → H Ω) (e : ℝ → ℝ),
        Represents s D ∧ WeakDirichlet ν b 1 δ F D z G ∧ z 0 = curl Ω x ∧
        Passage w.mean.dom Y (lifted l r) σ (δ*ν) D (injected s z) e := by
  obtain ⟨C,hC⟩ := old_bound w.mean.dom hν B
  have h₁ : Tendsto (fun δ : ℝ => Real.sqrt δ * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).mul_const C
  have h₂ : Tendsto (fun δ : ℝ => δ * ν) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0) (a := (0:ℝ)))).mul_const ν
  have hp : 0 < σ^4 := by positivity
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,h₁.eventually (gt_mem_nhds hp),
    h₂.eventually (gt_mem_nhds hp)] with δ hδ hε hκ
  intro b F x s hg hb hf hB
  have hf' := fastTime_memLp hδ.1 zero_le_one hb le_rfl hf
  obtain ⟨G,hm,he⟩ := hg
  obtain ⟨M,hM,hE⟩ := l.motion_multiplier (continuous_zero : Continuous (0 : ℝ → ℝ))
    (signal_smooth r σ b δ).continuous hm he
  obtain ⟨D,hD,hd⟩ := drift_pullback s hδ.1 zero_lt_one M hM hE
  obtain ⟨z,H,hz,hi⟩ := w.mean.dom.drift_solution hν zero_lt_one hδ.1 F hf' D hD
    (hd.mono fun _ ht => ht.1) (curl Ω x)
  have hrep : Represents s D := hd.mono fun _ ht => ht.2
  obtain ⟨u,hu,hcost⟩ := hC hδ.1 hδ.2.le hb hf hz (by rwa [hi])
  exact ⟨D,z,H,_,hrep,hz,hi,mul_pos hδ.1 hν,hκ.le,
    injected_path s ⟨G,hm,he⟩ hσ hδ.1 hb hf hrep hz,injected_zero s hδ.1 hi,
    split_near s hy hσ hδ.1 hrep hu,fun t ht => (hcost t ht).trans hε.le⟩

end SingleControl.Reversal
