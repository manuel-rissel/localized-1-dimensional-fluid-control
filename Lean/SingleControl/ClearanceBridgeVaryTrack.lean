module
public import SingleControl.ClearanceBridgeVaryPath

/-! # Uniform comparison of signed flow paths up to their first possible contact -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open Metric SingleControl.Chart Planar.ArcControl
variable {Ω Γ K : Set Plane} {c : Arcs Ω Γ} {ψ χ : Plane → ℝ}
  {g : Extension.Flow K ψ} {B : Extension.Flow (closure Ω) χ} {x : Plane}
  {s t r T L M : ℝ}

theorem track (dom : Domain Ω Γ) (hg : g.Z ∈ sources Ω (inlet c))
    (hB : B.Z ∈ sources Ω (inlet c)) (hT : 0 < T) (hr : 0 < r)
    (hl : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      ‖T • g.Z x - T • g.Z y‖ ≤ L * ‖x-y‖)
    (hb : ∀ x ∈ closure Ω, ‖(-r) • B.Z x - T • g.Z x‖ ≤ r*M)
    (hx : x ∈ closure Ω) (hs : s ∈ Icc 0 T)
    (hg' : ∀ t ∈ Icc 0 s, g.Φ t x ∉ inlet c)
    (ht : ∀ t ∈ Icc 0 s, ∀ y, dist y (g.Φ t x) ≤ gronwallBound 0 L (r*M) 1 →
      y ∉ inlet c) :
    (∀ b ∈ Icc 0 (s/T*r), B.Φ (-b) x ∉ inlet c) ∧
      dist (B.Φ (-(s/T*r)) x) (g.Φ s x) ≤ gronwallBound 0 L (r*M) 1 := by
  have ht₀ := div_nonneg hs.1 hT.le
  have ht₁ := (div_le_one hT).mpr hs.2
  have cp (a) (ha : a ∈ Icc 0 (s/T))
      (h : ∀ b ∈ Ico 0 a, B.Φ (b*(-r)) x ∉ inlet c) :
      dist (B.Φ (a*(-r)) x) (g.Φ (a*T) x) ≤ gronwallBound 0 L (r*M) 1 := by
    apply Signed.tracking hl hb (by rw [abs_of_nonneg ha.1]; exact ha.2.trans ht₁)
    · intro b h₁
      by_cases hz : a = 0
      · rwa [hz,zero_mul,zero_mul,B.identity]
      rw [mul_right_comm,mul_neg]
      have hp := lt_of_le_of_ne ha.1 (Ne.symm hz)
      have hpos := mul_nonneg ha.1 h₁.1
      refine (preserve dom hB (interval ?_ (mul_nonneg hpos hr.le)) hx).1
      intro u hu
      have hv := (div_le_iff₀ hr).mpr hu.2
      have hsmall := mul_lt_of_lt_one_right hp h₁.2
      simpa only [mul_neg,div_mul_cancel₀ _ hr.ne'] using
        h (u/r) ⟨div_nonneg hu.1 hr.le,hv.trans_lt hsmall⟩
    intro b h₁
    have hab := mul_nonneg ha.1 hT.le
    have hpos := mul_nonneg hab h₁.1
    refine (preserve dom hg ?_ hx).1
    rw [uIcc_of_le hpos]
    exact fun _ hu => hg' _ ⟨hu.1,hu.2.trans ((mul_le_of_le_one_right hab h₁.2.le).trans
      ((le_div_iff₀ hT).mp ha.2))⟩
  have hsafe : ∀ b ∈ Icc 0 (s/T), B.Φ (b*(-r)) x ∉ inlet c := by
    intro b hb' h
    let P := Icc 0 (s/T) ∩ (fun b => B.Φ (b*(-r)) x) ⁻¹' inlet c
    have hc : IsCompact P := isCompact_Icc.inter_right ((Signed.inlet_closed c).preimage
      (B.joint.continuous.comp ((continuous_id.mul continuous_const).prodMk continuous_const)))
    obtain ⟨a,ha,hm⟩ := hc.exists_isMinOn ⟨b,hb',h⟩ continuous_id.continuousOn
    refine ht _ ⟨mul_nonneg ha.1.1 hT.le,(le_div_iff₀ hT).mp ha.1.2⟩ _
      (cp a ha.1 ?_) ha.2
    intro u hu he
    exact hu.2.not_ge (hm (show u ∈ P from ⟨⟨hu.1,hu.2.le.trans ha.1.2⟩,he⟩))
  refine ⟨?_,?_⟩
  · intro b hb'
    simpa only [mul_neg,div_mul_cancel₀ _ hr.ne'] using
      hsafe (b/r) ⟨div_nonneg hb'.1 hr.le,(div_le_iff₀ hr).mpr hb'.2⟩
  simpa only [mul_neg,div_mul_cancel₀ _ hT.ne'] using
    cp _ (right_mem_Icc.mpr ht₀) (fun _ h => hsafe _ (Ico_subset_Icc_self h))

end SingleControl.ClearanceBridge.Vary
