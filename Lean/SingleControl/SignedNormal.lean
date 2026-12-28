module
public import SingleControl.SignedPackets

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Identification of the normal test and the actual outward cut -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


variable {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}


open SingleControl.Separate
open scoped InnerProductSpace
variable {m : Cut.OutwardLift p Y}

theorem normal_ae (dom : Domain Ω Γ) (hY : ProfileLift p Y)
    (h : Separate.Normal p s) :
    ⇑Y =ᵐ[volume.restrict Ω] fun x => -vector (Extension.field s.ψ x) := by
  let pa := p.gates
  obtain ⟨d,hd,hs⟩ := h
  obtain ⟨j,hj,hj'⟩ := s.jet dom hs.harmonic
  have he : ⇑(-(j.val 0)) =ᵐ[volume.restrict Ω] fun x => -vector (Extension.field s.ψ x) := by
    filter_upwards [Lp.coeFn_neg (j.val 0),hj'] with x hx hx'
    rw [hx,Pi.neg_apply,hx']
  suffices hh : ProfileLift p (-(j.val 0)) by rwa [hY.unique hh dom]
  refine ⟨⟨_,(vectorEquiv.contDiff.comp (Extension.field_smooth s.smooth)).neg,he⟩,
    ⟨-j,rfl,?_⟩,?_⟩
  · change curlJet Ω (-j.val) = 0
    rw [map_neg,hj,neg_zero]
  intro ψ hψ hk
  have hz : tsupport (-GatePair.P₁) ⊆ Icc (1:ℝ) 4 := by
    rw [tsupport_neg]
    exact GatePair.P₁_localized
  have hw := hs.weak_flux (domain_whole_wall dom) hd.oriented
    GatePair.P₁_smooth.continuous.neg hz hj' ψ hψ hk
  rw [← inner_ofTest Ω (Spatial.gradient ψ) (continuous_gradient hψ) (compact_gradient hk),
    inner_neg_right,inner_ofTest,hw]
  refine Eq.trans ?_ ((p.normal_integral hd 1 0 hψ.continuous).trans ?_)
  · simp only [Pi.neg_apply,Prod.fst_neg,mul_neg,integral_neg,neg_neg,
      one_smul,zero_smul,add_zero]
  simp [Planar.Wall.q₀]

theorem cut_field (dom : Domain Ω Γ) (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y) :
    EqOn m.Z (Extension.field (normalStream dom p).ψ) (closure Ω) := by
  let s := normalStream dom p
  have hs := (Extension.field_smooth s.smooth).continuous
  have he : m.Z =ᵐ[volume.restrict Ω] Extension.field s.ψ := by
    filter_upwards [m.signed,normal_ae dom hY (normal_spec dom p)] with x hx hx'
    exact vectorEquiv.injective (neg_inj.mp (hx.symm.trans hx'))
  exact (Measure.eqOn_open_of_ae_eq he dom.isOpen m.smooth.continuous.continuousOn
    hs.continuousOn).closure m.smooth.continuous hs

theorem cut_components (dom : Domain Ω Γ) (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y)
    {y : ℝ} (hy : y ∈ Ioo 0 c.L) :
    components c (fun x => vector (m.Z x)) y =
      components c (Jgrad (normalStream dom p).ψ) y := by
  have hx := (c.frontier_mem dom (Or.inl (Ioo_subset_Icc_self hy))).1
  simp only [components,cut_field dom hY m hx,Jgrad_eq]

theorem cut_test (dom : Domain Ω Γ) (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y)
    (B : Inlet.Band p t) (i : Inlet.Fibre p t) {y : ℝ} (hy : y ∈ Ioo B.low B.high) :
    B.Xtest i (Separate.Y dom p) y =
      B.probe i (components c (fun x => vector (m.Z x))) y := by
  have hx := Inlet.positive_preimage p (B.positive.trans hy.1) (B.right y hy i)
  rw [X_normalization dom B i hy]
  simp only [Inlet.Band.probe,cut_components dom hY m hx]

end SingleControl.Signed
