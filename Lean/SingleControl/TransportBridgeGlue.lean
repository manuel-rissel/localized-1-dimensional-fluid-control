module
public import SingleControl.TransportBridgePrior

/-! # Connecting time windows to the physical Green identities -/

@[expose] public noncomputable section
namespace SingleControl.TransportBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

variable {Q : Scalar Ω →L[ℝ] Scalar Ω} [CompactSpace K] [T2Space K]
  {B : K → ℝ → ℝ} {J : Set ℝ}

variable {F : ℝ → H Ω} {x : Solenoidal Ω} {w z : Scalar Ω}

theorem add_acts (ha : 0 ≤ a) (hab : a ≤ b)
    (h : Acts dom c Y φ 0 a F α x w)
    (hα : ∀ t, a ≤ t → α t = 0)
    (hz : Acts dom c Y φ a b F 0 (recover dom w) z) :
    Acts dom c Y φ 0 b F α x z := by
  intro U hU hx
  have hw := h U (hU.part le_rfl hab (Set.eqOn_refl _ _)) hx
  exact hz U (hU.part ha le_rfl fun _ ht => hα _ ht.1) hw

theorem append_acts (hb : 0 ≤ b) (ht : b ≤ T)
    (h : Acts dom c Y φ 0 b F α x w)
    (hα : ∀ t, b ≤ t → α t = 0)
    (hβ : Window b T L η β)
    (hz : Acts dom c Y φ b T F β (recover dom w) z) :
    Acts dom c Y φ 0 T F (α+β) x z := by
  intro U hU hx
  have h₁ : EqOn (α+β) α (Icc 0 b) := fun _ ht => by
    rw [Pi.add_apply,hβ.piece.left ht.2,add_zero]
  have h₂ : EqOn (α+β) β (Icc b T) := fun _ ht => by
    rw [Pi.add_apply,hα _ ht.1,zero_add]
  exact hz U (hU.part hb le_rfl h₂) (h U (hU.part le_rfl ht h₁) hx)

theorem physical (h : Acts dom c Y φ 0 T F α x z) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0) (hT : 0 < T)
    (hα : ContDiff ℝ ∞ α) (hcompact : HasCompactSupport α) (hs : tsupport α ⊆ Ioo 0 T)
    {f : Drive Ω T} (hf : ⇑f =ᵐ[time T] F) :
    Ends p φ 1 T x.val F α (reconstruction dom.curl_bijective z) := by
  obtain ⟨a,ha,ht,hsub⟩ : ∃ a, 0 < a ∧ a < T ∧ tsupport α ⊆ Icc a T := by
    rcases (tsupport α).eq_empty_or_nonempty with he | he
    · exact ⟨_,half_pos hT,half_lt_self hT,by simp [he]⟩
    obtain ⟨a,ha,hm⟩ := IsCompact.exists_isMinOn hcompact he continuous_id.continuousOn
    exact ⟨a,(hs ha).1,(hs ha).2,fun _ ht => ⟨hm ht,(hs ht).2.le⟩⟩
  obtain ⟨M,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨g,hg⟩ := joint_trace hφ hα.continuous T
  obtain ⟨B,hB,hb⟩ := hY.velocity dom hα.continuous T
  obtain ⟨v,U,hu⟩ := solve dom zero_lt_one hT l x.property hb hB f (wallSignal_trace dom g)
  have hi : U 0 = x.val := by
    obtain ⟨_,_,_,_,hw⟩ := hu.2
    exact Path.initial hw
  have hz := h U (run_of_solution dom hY hα.continuous hf hg (x := x) hu) hi
  obtain ⟨w,hw,he⟩ := one_profile_endpoint dom hY hφ hne zero_lt_one ha ht hα hsub hf hg hu
  have h' : w = reconstruction dom.curl_bijective z := val_injective dom.isOpen (hw.trans hz)
  rwa [h'] at he

end SingleControl.TransportBridge
