module
public import SingleControl.ClearanceBridgeVaryIncoming

/-! # Common forward durations across a compact range of clock amplitudes -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open Metric SingleControl.Bracket

variable {K K' Ω Γ A : Set Plane} {u v : Plane → ℝ}
    {σ R : ℝ}

variable [pa : GatePair] {c : Chart Ω Γ} {w : HarmonicLifts c} {l : TraceLifts w}
    {ν r : ℝ} {I U : Set Plane} {ρ g : Plane → ℝ}
    {Y : Extension.Flow (closure Ω) u}

def Push (l : TraceLifts w) (Y : Extension.Flow (closure Ω) u)
    (Z : Extension.Flow (closure Ω) v) (ν r R d : ℝ) (I : Set Plane) :=
  ∀ θ > 0, ∀ᶠ S : ℝ in 𝓝[>] 0, ∀ r₀ > 0, ∀ M ≥ 0, ∀ B : ℝ, ∀ ι > 0,
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ N ≥ M, ∀ σ ∈ Icc r₀ S, ∀ b ≥ δ, ∀ F : ℝ → H Ω,
      MemLp F 2 (volume.restrict (Icc 0 b)) → ∀ x : X Ω,
      (∃ s : Forward l ν r σ b δ F x, s.graphBound) ∧
      (‖curl Ω x‖^2 + Cut.tail ν b δ F ≤ B → Real.sqrt (Cut.tail ν b δ F) ≤ ι →
        ∀ s : Forward l ν r σ b δ F x, s.graphBound →
        ∀ A : Set Plane, Clear Ω A I R d (posPath Y Z σ) → ∀ β : ℝ,
          Moves Ω A (posPath Y Z σ) (curl Ω x) (s.z b) β M N (θ*S^3) ι)

theorem push (hy : Realizes l r Y) (hν : 0 < ν)
    (hI : I ⊆ frontier Ω) (hne : I.Nonempty) (ho : IsOpen U) (hu : frontier Ω ∩ U ⊆ I)
    (ha : closure (frontier Ω ∩ Function.support (lifted l r)) ⊆ U)
    (hρ : Injection.Depth Ω ρ)
    (hon : ∀ x ∈ frontier Ω, lifted l r x ≠ 0 → 0 < Reversal.speed ρ Y.Z x)
    (hg : ContDiff ℝ ∞ g) (hl : ∀ x ∈ Ω, planarLap g x = 0)
    (hw : EqOn g (weight (Reversal.speed ρ Y.Z) (lifted l r)) (frontier Ω))
    (Z : Extension.Flow (closure Ω) (-g)) {d : ℝ} (hd : 0 < d)
    (hR : Ω ⊆ closedBall (0:Plane) R) :
    Push l Y Z ν r R d I := by
  have hsm : ContDiff ℝ ∞ (lifted l r) := contDiff_const.mul l.scalar.smooth
  obtain ⟨L,hL,hh⟩ := sweep_follows Y Z w.mean.dom hsm.continuous hne hd hR
  obtain ⟨K,hK,_,hk⟩ := max_incoming w.mean.dom hsm.continuous
  intro θ hθ
  obtain ⟨ε,hε,hε'⟩ := hh θ hθ
  filter_upwards [self_mem_nhdsWithin,downward hε',
    uniform_precision hy hν hI hne ho hu ha hρ hon hg hl hw hd hε] with S hS h₁ h₂
  have hS' : 0 < S := hS
  intro r₀ h₀ M hM B ι hι
  obtain ⟨a,ha'⟩ := decay_small M (half_pos hι)
  have hq : 0 < θ * S^3 := by positivity
  filter_upwards [self_mem_nhdsWithin,room_small ν a L hq,h₂ r₀ h₀ _ (half_pos hι) B]
    with δ hδ hr h₃
  have hδ' : 0 < δ := hδ
  refine ⟨M+S/δ*K,le_add_of_nonneg_right (by positivity),?_⟩
  intro σ hs b hb F hf x
  have hp := h₀.trans_le hs.1
  obtain ⟨hex,h₄⟩ := h₃ σ hs b hb F hf x
  refine ⟨hex,?_⟩
  intro hB hcost s hsg A hclear β
  obtain ⟨D,z,G,e,_,hz,hi,hp',ht⟩ := h₄ hB s hsg
  have hv : Accurate w.mean.dom Z I σ ε d (injected s z) := by
    intro t ht'
    filter_upwards [ht t ht',ae_restrict_mem w.mean.dom.isOpen.measurableSet] with y hy hyΩ
    intro hy'
    rw [← signed g Z y hyΩ]
    exact (hy hy').2
  obtain ⟨W,hW⟩ := hp'.path
  have ht' : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hm := forward_size s hp hδ' (hk _ _ _ W hp'.positive hW hp'.zero 1 ht')
  have hc := forward_local Y Z s hδ' hclear hd
    ((ht 1 ht').mono (fun _ h h' => (h h').1))
  have hm' := hm.mono fun _ hy => hy.trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs.2 hδ'.le) hK)
  have he := moves_of_path (B := β) w.mean.dom hν hδ' (by simpa using sub_nonneg.mpr hb)
    hf hz hM hL hq hr ha' hcost (a := posPath Y Z σ) (V := sweep Y Z σ)
    (fun y hy hyA => ⟨posPath_end Y Z σ y,plus_path Y Z σ _,
      by
        obtain ⟨e,he,hb⟩ := h₁ σ ⟨hp,hs.2⟩ hp' hv _ (hclear y hy hyA)
        exact ⟨e,he,hb.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hs.2 3) hθ.le)
          (arcWeight_pos L).le)⟩⟩) hm' hc
  rwa [hi,add_sub_cancel] at he

end SingleControl.ClearanceBridge.Vary
