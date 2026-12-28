module
public import SingleControl.PassageDrift
public import SingleControl.FrontLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Harmonic velocity and leakage for the injected component in the coupled drift -/
@[expose] public section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology

variable {K Ω Γ A U : Set Plane} {m ρ g F : Plane → ℝ} (Y : Extension.Flow K m)
local notation "μ" => volume.restrict Ω

theorem passage_limit (dom : Domain Ω Γ) (hA : A ⊆ frontier Ω) (hne : A.Nonempty)
    (ho : IsOpen U) (hu : frontier Ω ∩ U ⊆ A) (ha : closure (frontier Ω ∩ Function.support F) ⊆ U)
    (hρ : Injection.Depth Ω ρ) (hf : ContDiff ℝ ∞ F)
    (hon : ∀ x ∈ frontier Ω, F x ≠ 0 → 0 < speed ρ Y.Z x)
    (hg : ContDiff ℝ ∞ g) (hl : ∀ x ∈ Ω, planarLap g x = 0)
    (hw : EqOn g (weight (speed ρ Y.Z) F) (frontier Ω))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M ≥ 0, ∀ ε > 0, ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ {κ D z e}, Passage dom Y F σ κ D z e →
      ∀ s ∈ Icc (0:ℝ) 1, ∀ᵐ x ∂μ, δ ≤ infDist x A →
         σ/κ * |z s x| ≤ M*κ/σ^3 ∧
         dist (curlVelocity dom (z s) x) ((-(σ^2 * moment s)) • turn (gradient g x)) ≤ σ^2*ε := by
  have hsub (y) (hy : y ∈ frontier Ω) (h : F y ≠ 0) : y ∈ A :=
    hu ⟨hy,ha (subset_closure ⟨hy,h⟩)⟩
  obtain ⟨q,hq,M,hM,ht⟩ := leakage dom Y hf.continuous hsub
  obtain ⟨R,_,hr⟩ := refined (Y := Y) dom hA hne hq hM
  obtain ⟨k,hk,_,hv⟩ := harmonic_limit Y dom hA hne ho hu ha hρ hf hon hg hl hw hδ q
  have hq' : Tendsto (fun σ : ℝ => q*σ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0) (a := (0:ℝ)))).const_mul q
  refine ⟨2*M,by positivity,?_⟩
  intro ε hε
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,ht,hv R ε hε,hq'.eventually (gt_mem_nhds hδ)]
    with σ hσ htail hlimit hs'
  intro κ D z e h s hs
  obtain ⟨r,hn,he⟩ := hr (Ioo_subset_Ioc_self hσ) h (htail h)
  obtain ⟨W,hW⟩ := h.path
  have he' := (htail h s hs).2
  have hg' := hlimit κ D z W r h.positive h.small hW h.zero hn he s hs
    (he'.mono fun x hx hdist =>
      (hx ((mul_le_mul_of_nonneg_right hk hσ.1.le).trans_lt hdist)).1)
  filter_upwards [he',hg'] with x hx hx'
  intro hdist
  exact ⟨(hx (hs'.trans_le hdist)).2,hx' hdist⟩

end SingleControl.Reversal
