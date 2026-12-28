module
public import SingleControl.TransportBridgeGlue

/-! # A common appended coefficient for the entire compact family -/

@[expose] public noncomputable section
namespace SingleControl.TransportBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

variable {Q : Scalar Ω →L[ℝ] Scalar Ω} [CompactSpace K] [T2Space K]
  {B : K → ℝ → ℝ} {J : Set ℝ}

/-- Continuous physical terminal vorticities for every representative of
the external force. No value of the terminal velocity is postulated. -/
def Response (dom : Domain Ω Γ) (p : Densities c) (φ : ℝ → ℝ) (ν T : ℝ)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (B : K → ℝ → ℝ)
    (Z : C(K,Scalar Ω)) : Prop :=
  ∀ k G, ⇑(F k) =ᵐ[time T] G →
    Ends p φ ν T (X k).val G (B k) (reconstruction dom.curl_bijective (Z k))

variable {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} {Z : C(K,Scalar Ω)}

omit [CompactSpace K] [T2Space K] in
theorem Response.unit (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0) (hT : 0 < T)
    (hs : ∀ k, ContDiff ℝ ∞ (B k)) (hc : ∀ k, HasCompactSupport (B k))
    (hi : ∀ k, tsupport (B k) ⊆ Ioo 0 T)
    (h : ∀ k, Acts dom c Y φ 0 T (F k) (B k) (X k) (Z k)) :
    Response dom p φ 1 T X F B Z := by
  intro k G hg
  exact physical ((h k).force le_rfl le_rfl hg) hY hφ hne hT (hs k) (hc k) (hi k) hg

omit [CompactSpace K] [T2Space K] in
theorem Prior.exists_response (h : Prior T a B) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0) (hT : 0 < T)
    (hv : ∀ k, Acts dom c Y φ 0 T (F k) (B k) (X k) (Z k)) :
    Response dom p φ 1 T X F B Z := by
  obtain ⟨J,hB⟩ := h.background
  refine Response.unit hY hφ hne hT (fun k => (hB.valid k).smooth)
    (fun k => (hB.valid k).compact) ?_ hv
  intro k
  simpa only [sub_self] using (hB.valid k).support

omit [CompactSpace K] [T2Space K] in
theorem Prior.add_response (h : Prior T a B) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0) (ha : 0 ≤ a) (ht : a < T)
    (hβ : Window a T L η β)
    (hv : ∀ k, Acts dom c Y φ 0 T (F k) (B k + β) (X k) (Z k)) :
    Response dom p φ 1 T X F (fun k => B k + β) Z := by
  obtain ⟨J,hB⟩ := h.background
  refine Response.unit hY hφ hne (ha.trans_lt ht)
    (fun k => (hB.valid k).smooth.add hβ.piece.smooth)
    (fun k => (hB.valid k).compact.add hβ.piece.compact) ?_ hv
  intro k
  refine (tsupport_add _ _).trans (union_subset ?_
    (hβ.piece.support.trans (Ioo_subset_Ioo_left ha)))
  simpa only [sub_self] using (hB.valid k).support

theorem Short.compare (h : Short dom c Y φ Q L) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : Prior T a B) :
    ∃ β, Window a T L η β ∧ ∃ V Z : C(K,Scalar Ω),
      Response dom p φ 1 T X F B V ∧
      Response dom p φ 1 T X F (fun k => B k + β) Z ∧
      ∀ k, ‖Z k - Q (V k)‖ < ε := by
  obtain ⟨b,hab,hb⟩ := exists_between ht
  obtain ⟨W,hW⟩ := hB.initial (dom := dom) hY hφ ha hab hb X F
  have hb' := ha.trans_lt hab
  have hT := hb'.trans hb
  obtain ⟨V,hV,hv⟩ := free_parameters (c := c) (Y := Y) (φ := φ) dom hb' hb W F
  obtain ⟨γ,hγ,δ,hδ,hu⟩ := h.finish hT le_rfl hη he V F
  obtain ⟨t,ht',U,hU⟩ := hv γ hγ δ hδ
  obtain ⟨hbt,hd⟩ := max_lt_iff.mp ht'.1
  have hm := max_lt (hb'.trans hbt) hd
  obtain ⟨β,hβ,Z,hZ⟩ := hu t ⟨hm,ht'.2⟩ U (fun k => (hU k).2)
  have hβ' := hβ.earlier (hab.trans hbt).le
  refine ⟨β,hβ',V,Z,hB.exists_response hY hφ hne hT ?_,
    hB.add_response hY hφ hne ha ht hβ' ?_,fun k => (hZ k).2⟩
  · intro k
    exact add_acts hb'.le hb.le (hW k) (hB.zero hab k) (hV k)
  intro k
  have hp := add_acts hb'.le hbt.le (hW k) (hB.zero hab k) (hU k).1
  exact append_acts (hb'.trans hbt).le ht'.2.le hp (hB.zero (hab.trans hbt) k) hβ (hZ k).1

end SingleControl.TransportBridge
