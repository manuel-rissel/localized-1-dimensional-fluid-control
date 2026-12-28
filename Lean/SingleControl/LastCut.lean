module
public import SingleControl.LastCutBound
public import SingleControl.ResetEvolutionCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Common duration on compact vorticity and force families -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}


variable [pa : GatePair] {c : Chart Ω Γ} {w : HarmonicLifts c} {l : TraceLifts w}
  {D : Drift Ω} {z v : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B C : ℝ}

variable {Q : Set (Scalar Ω)} {P : Set (Reset.Drive Ω b)}

omit pa in
theorem tail_small (hν : 0 < ν) (hb : 0 < b) (hp : IsCompact P) (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < b ∧ ∀ f ∈ P, tail ν b δ (⇑f) ≤ ε^2 := by
  obtain ⟨d,hd,hdb,ht⟩ := Reset.compact_drive_tail hb hp (by positivity : 0 < ν * ε^2)
  have h₀ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [h₀.eventually (gt_mem_nhds hd),self_mem_nhdsWithin] with δ hδ hδ'
  refine ⟨hδ.trans_le hdb,?_⟩
  intro f hf
  have h : 0 < δ := hδ'
  rw [tail,mul_one,← Reset.cost_eq (sub_le_self _ h.le)]
  apply (inv_mul_le_iff₀ hν).mpr
  exact (Reset.cost_mono (Ioo_subset_Ioo_left (sub_le_sub_left hδ.le _))
    ((Lp.memLp f).mono_measure (Measure.restrict_mono_set _
      (Icc_subset_Icc_left (sub_nonneg.mpr hdb))))).trans (ht f hf)

/-- One and the same negative control works for the whole family.
The preceding gap may change the incoming value by up to ε/3. -/
theorem last_cut (l : TraceLifts w) (hν : 0 < ν) (hL : 0 < L) (hb : 0 < b)
    (hc : IsCompact Q) (hp : IsCompact P) (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < b ∧ ∀ f ∈ P, ∀ x : X Ω,
      (∃ s : Segment l ν L b δ (⇑f) x, s.graphBound) ∧
      ∀ s : Segment l ν L b δ (⇑f) x, s.graphBound → ∀ q ∈ Q, ‖curl Ω x-q‖ ≤ ε/3 →
        ‖s.z b - (last (outward w) w.mean.dom.isOpen L hL.le).operator w.mean.dom.isOpen q‖ < ε := by
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn continuous_id.continuousOn
  have h : 0 < ε/3 := by positivity
  have hB : 0 ≤ (ε/3 + R)^2 + (ε/3)^2 := by positivity
  filter_upwards [last_cut_bound l hν hL hB hc h,tail_small hν hb hp h,
    self_mem_nhdsWithin] with δ hδ ht hd
  refine ⟨hd,ht.1,fun f hf x => ⟨segment_exists l hν L hd ht.1.le x (Lp.memLp f),?_⟩⟩
  intro s hg q hq hi
  have hx : ‖curl Ω x‖ ≤ ε/3 + R :=
    (norm_le_norm_sub_add _ _).trans (add_le_add hi (hR q hq))
  have ha := hδ s hg ht.1.le (Lp.memLp f)
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2) (ht.2 f hf)) q hq
  exact ha.trans_le (by linarith only [hi,Real.sqrt_le_iff.mpr ⟨h.le,ht.2 f hf⟩])

end SingleControl.Cut
