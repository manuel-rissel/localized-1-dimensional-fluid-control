module
public import SingleControl.ClearanceBridgeVaryForward
public import SingleControl.ClearanceBridgeVaryReturn

/-! # Simultaneous amplitude estimates for positive and return legs -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open SingleControl.Reset
variable {Ω Γ I K K' : Set Plane} {u v : Plane → ℝ}
  {Y : Extension.Flow (closure Ω) u} {Z : Extension.Flow (closure Ω) v}
  {a b c δ σ T M M' N d R ν q θ ι β : ℝ} {P : Set (Drive Ω T)}
  {x y z : Scalar Ω}


def ReadyRange (G : ℝ → RunLeg Ω) (I : Set Plane) (R d : ℝ) (path : ℝ → Plane → ℝ → Plane)
    (lo hi q : ℝ) : Prop :=
  ∀ {T : ℝ} {P : Set (Drive Ω T)}, IsCompact P →
    ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ T → ∀ M ≥ 0, ∀ N : ℝ,
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ M', ∀ σ ∈ Icc lo hi, Reversal.Available (G σ) I R d (path σ) P a b M M' N q δ

def ReturnReadyRange (G : ℝ → RunLeg Ω) (I : Set Plane) (R d : ℝ) (path : ℝ → Plane → ℝ → Plane)
    (lo hi q : ℝ) : Prop :=
  ∀ {T : ℝ} {P : Set (Drive Ω T)}, IsCompact P →
    ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ T → ∀ M ≥ 0, ∀ N : ℝ,
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ σ ∈ Icc lo hi, Reversal.Available (G σ) I R d (path σ) P a b M M N q δ

variable [pa : GatePair] {d₀ : Chart Ω Γ} {w : HarmonicLifts d₀} {l : TraceLifts w}

theorem Push.ready (h : Push l Y Z ν β R d I) (hν : 0 < ν)
    (hθ : 0 < θ) :
    ∀ᶠ hi : ℝ in 𝓝[>] 0, ∀ lo > 0,
      ReadyRange (pushRun l ν β) I R d (posPath Y Z) lo hi (θ*hi^3) := by
  filter_upwards [h θ hθ,self_mem_nhdsWithin] with σ hh hσ
  have hσ' : 0 < σ := hσ
  let q := θ*σ^3
  have hq : 0 < q := by unfold q; positivity
  intro lo hlo T P hp a b ha hab hb M hm N
  filter_upwards [hh lo hlo M hm (N^2+q^2) q hq,short_head hν ha (hab.trans_le hb) hp hq,
    Ioo_mem_nhdsGT (sub_pos.mpr hab)] with δ hδ hF ht
  obtain ⟨M',hm',hr⟩ := hδ
  refine ⟨M',?_⟩
  intro s hw
  refine ⟨ht.1,by linarith only [ht.2],hm',?_⟩
  intro F hf x hx
  have hmem := (Lp.memLp F).mono_measure (Measure.restrict_mono_set _
    (Icc_subset_Icc_right hF.2.1.le))
  obtain ⟨⟨s,hs⟩,hs'⟩ := hr s hw (a+δ) (le_add_of_nonneg_left ha) _ hmem
    (reconstruction w.mean.dom.curl_bijective x)
  rw [curl_reconstruction] at hs'
  refine ⟨⟨_,s,hs,rfl⟩,?_⟩
  rintro y ⟨s',hs'',rfl⟩
  obtain ⟨hf₁,hf₂⟩ := hF.2.2 F hf
  exact hs' (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2) hf₁) hf₂ s' hs''

theorem Pull.ready (h : Pull l Y ν R) (hν : 0 < ν)
    (hq : 0 < q) {lo hi : ℝ} (hl : 0 < lo) (hh : hi ≤ 1) :
    ReturnReadyRange (pullRun l ν) I R d (negPath Y) lo hi q := by
  intro T P hp a b ha hab hb M hm N
  filter_upwards [h q hq M hm (N^2+q^2) q hq,short_head hν ha (hab.trans_le hb) hp hq,
    Ioo_mem_nhdsGT (sub_pos.mpr hab)] with δ hr hF ht
  intro s hw
  refine ⟨ht.1,by linarith only [ht.2],le_rfl,?_⟩
  intro F hf x hx
  have hmem := (Lp.memLp F).mono_measure (Measure.restrict_mono_set _
    (Icc_subset_Icc_right hF.2.1.le))
  obtain ⟨⟨s,hs⟩,hs'⟩ := hr s ⟨hl.le.trans hw.1,hw.2.trans hh⟩ (a+δ) (le_add_of_nonneg_left ha) _ hmem
    (reconstruction w.mean.dom.curl_bijective x)
  rw [curl_reconstruction] at hs'
  refine ⟨⟨_,s,hs,rfl⟩,?_⟩
  rintro y ⟨s',hs'',rfl⟩
  obtain ⟨hf₁,hf₂⟩ := hF.2.2 F hf
  intro A ha' B
  exact hs' (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2) hf₁) hf₂ s' hs'' A
    (fun y hy hyA t ht' => (ha' y hy hyA t ht').1) B

end SingleControl.ClearanceBridge.Vary
