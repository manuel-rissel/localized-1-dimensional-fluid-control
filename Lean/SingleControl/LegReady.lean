module
public import SingleControl.HeadForce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Common durations for nonlinear passages with arbitrary bounded input and compact forcing -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
open SingleControl.Reset

variable {Ω Γ I K K' : Set Plane} {u v : Plane → ℝ}
  {Y : Extension.Flow (closure Ω) u} {Z : Extension.Flow (closure Ω) v}
  {a b c δ σ T M M' N d R ν q θ ι β : ℝ} {P : Set (Drive Ω T)}
  {x y z : Scalar Ω}


abbrev RunLeg (Ω : Set Plane) :=
  ℝ → ℝ → (ℝ → H Ω) → Scalar Ω → Scalar Ω → Prop

def Available (G : RunLeg Ω) (I : Set Plane) (R d : ℝ) (path : Plane → ℝ → Plane)
    (P : Set (Drive Ω T)) (a b M M' N q δ : ℝ) : Prop :=
  0 < δ ∧ a+δ < b ∧ M ≤ M' ∧
    ∀ F ∈ P, ∀ x : Scalar Ω, ‖x‖ ≤ N →
      (∃ y, G a δ (⇑F) x y) ∧ ∀ y, G a δ (⇑F) x y → FollowsLeg Ω I R d path x y M M' q q

def Ready (G : RunLeg Ω) (I : Set Plane) (R d : ℝ) (path : Plane → ℝ → Plane)
    (q : ℝ) : Prop :=
  ∀ {T : ℝ} {P : Set (Drive Ω T)}, IsCompact P →
    ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ T → ∀ M ≥ 0, ∀ N : ℝ,
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ M', Available G I R d path P a b M M' N q δ

def ReturnReady (G : RunLeg Ω) (I : Set Plane) (R d : ℝ) (path : Plane → ℝ → Plane)
    (q : ℝ) : Prop :=
  ∀ {T : ℝ} {P : Set (Drive Ω T)}, IsCompact P →
    ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ T → ∀ M ≥ 0, ∀ N : ℝ,
      ∀ᶠ δ : ℝ in 𝓝[>] 0, Available G I R d path P a b M M N q δ

variable [pa : GatePair] {d₀ : Chart Ω Γ} {w : HarmonicLifts d₀} {l : TraceLifts w}

def pushRun (l : TraceLifts w) (ν β σ : ℝ) : RunLeg Ω :=
  fun a δ F x y => ∃ s : Forward l ν β σ (a+δ) δ F
    (reconstruction w.mean.dom.curl_bijective x), s.graphBound ∧ y = s.z (a+δ)

def pullRun (l : TraceLifts w) (ν σ : ℝ) : RunLeg Ω :=
  fun a δ F x y => ∃ s : Cut.Segment l ν σ (a+δ) δ F
    (reconstruction w.mean.dom.curl_bijective x), s.graphBound ∧ y = s.z (a+δ)

theorem Positive.ready (h : Positive l Y Z ν β R d I) (hν : 0 < ν)
    (hθ : 0 < θ) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, Ready (pushRun l ν β σ) I R d (posPath Y Z σ) (θ*σ^3) := by
  filter_upwards [h θ hθ,self_mem_nhdsWithin] with σ hh hσ
  have hσ' : 0 < σ := hσ
  let q := θ*σ^3
  have hq : 0 < q := by unfold q; positivity
  intro T P hp a b ha hab hb M hm N
  filter_upwards [hh M hm (N^2+q^2) q hq,short_head hν ha (hab.trans_le hb) hp hq,
    Ioo_mem_nhdsGT (sub_pos.mpr hab)] with δ hδ hF ht
  obtain ⟨M',hm',hr⟩ := hδ
  refine ⟨M',ht.1,by linarith only [ht.2],hm',?_⟩
  intro F hf x hx
  have hmem := (Lp.memLp F).mono_measure (Measure.restrict_mono_set _
    (Icc_subset_Icc_right hF.2.1.le))
  obtain ⟨⟨s,hs⟩,hs'⟩ := hr (a+δ) (le_add_of_nonneg_left ha) _ hmem
    (reconstruction w.mean.dom.curl_bijective x)
  rw [curl_reconstruction] at hs'
  refine ⟨⟨_,s,hs,rfl⟩,?_⟩
  rintro y ⟨s',hs'',rfl⟩
  obtain ⟨hf₁,hf₂⟩ := hF.2.2 F hf
  exact hs' (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2) hf₁) hf₂ s' hs''

theorem Negative.ready (h : Negative l Y ν R) (hν : 0 < ν)
    (hq : 0 < q) (σ : ℝ) :
    ReturnReady (pullRun l ν σ) I R d (negPath Y σ) q := by
  intro T P hp a b ha hab hb M hm N
  filter_upwards [h σ q hq M hm (N^2+q^2) q hq,short_head hν ha (hab.trans_le hb) hp hq,
    Ioo_mem_nhdsGT (sub_pos.mpr hab)] with δ hr hF ht
  refine ⟨ht.1,by linarith only [ht.2],le_rfl,?_⟩
  intro F hf x hx
  have hmem := (Lp.memLp F).mono_measure (Measure.restrict_mono_set _
    (Icc_subset_Icc_right hF.2.1.le))
  obtain ⟨⟨s,hs⟩,hs'⟩ := hr (a+δ) (le_add_of_nonneg_left ha) _ hmem
    (reconstruction w.mean.dom.curl_bijective x)
  rw [curl_reconstruction] at hs'
  refine ⟨⟨_,s,hs,rfl⟩,?_⟩
  rintro y ⟨s',hs'',rfl⟩
  obtain ⟨hf₁,hf₂⟩ := hF.2.2 F hf
  intro A ha' B
  exact hs' (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2) hf₁) hf₂ s' hs'' A
    (fun y hy hyA t ht' => (ha' y hy hyA t ht').1) B

end SingleControl.Reversal
