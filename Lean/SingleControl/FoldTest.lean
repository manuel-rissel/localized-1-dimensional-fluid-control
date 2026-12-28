module
public import SingleControl.TiedData
public import SingleControl.LocalTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The test functions attached to a family of signed arcs -/
@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Rigidity SingleControl.Separate SingleControl.Tied
open FlowAnalysis.PlanarHarmonic
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι}

structure Test (F : Family dom p ι) where
  η : ℝ → ℝ
  smooth : ContDiff ℝ ∞ η
  compact : HasCompactSupport η
  supp : tsupport η ⊆ Ioo F.a F.b
  U : Switched.Stream
  harmonic : U.Harmonic Ω
  value : ∀ j s, s ∈ Ioo F.a F.b → U.ψ (c.ξ (F.e j*s+F.d j)) = F.e j * η s
  off : ∀ x ∈ frontier Ω, (∀ j s, s ∈ Ioo F.a F.b → c.ξ (F.e j*s+F.d j) ≠ x) → U.ψ x = 0
  normal : ∀ j s, s ∈ Ioo F.a F.b →
    wallD c U.ψ (F.e j*s+F.d j) = F.e j * wallD c U.ψ s

theorem test_exists (F : Family dom p ι) {η : ℝ → ℝ} (hs : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (hi : tsupport η ⊆ Ioo F.a F.b) :
    ∃ q : Test F, q.η = η := by
  obtain ⟨u,h,v,w,d⟩ := F.lift η hs hc hi
  exact ⟨⟨η,hs,hc,hi,u,h,v,w,d⟩,rfl⟩

theorem base_inside (F : Family dom p ι) : Ioo F.a F.b ⊆ Ioo 0 c.L := by
  intro t ht
  simpa only [F.e_base,F.d_base,one_mul,add_zero] using F.inside F.base t ht

theorem Test.base (q : Test F) {t : ℝ} (h : t ∈ Ioo F.a F.b) :
    q.U.ψ (c.ξ t) = q.η t := by
  simpa only [F.e_base,F.d_base,one_mul,add_zero] using q.value F.base t h

end SingleControl.Fold

