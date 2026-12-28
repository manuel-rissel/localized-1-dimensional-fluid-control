module
public import SingleControl.MirrorSymmetry
public import SingleControl.SeparateDirichlet
public import SingleControl.SeparateCollarJet

/-! # The arclength and Cauchy data of the tied family -/

@[expose] public noncomputable section
namespace SingleControl.Tied
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Rigidity SingleControl.Separate
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}

/-- Data on disjoint subarcs of the physical inlet. All curvatures refer
to positive arclength. The normal derivatives use the inward normal. -/
structure Family (dom : Domain Ω Γ) (p : Densities c) (ι : Type) [Fintype ι] where
  base : ι
  a : ℝ
  b : ℝ
  lt : a < b
  e : ι → ℝ
  d : ι → ℝ
  orient : ∀ j, e j = 1 ∨ e j = -1
  e_base : e base = 1
  d_base : d base = 0
  inside : ∀ j s, s ∈ Ioo a b → e j*s+d j ∈ Ioo 0 c.L
  apart : ∀ i j, i ≠ j → ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, e i*s+d i ≠ e j*t+d j
  f : ∀ j s, s ∈ Ioo a b → p.u (e j*s+d j) = p.u s
  Y : ∀ j s, s ∈ Ioo a b → Separate.Y dom p (e j*s+d j) = e j * Separate.Y dom p s
  curv : ∀ j s, s ∈ Ioo a b → curvature (inlet c) (e j*s+d j) = curvature (inlet c) s
  lift : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo a b →
    ∃ U : Switched.Stream, U.Harmonic Ω ∧
      (∀ j s, s ∈ Ioo a b → U.ψ (c.ξ (e j*s+d j)) = e j * η s) ∧
      (∀ x ∈ frontier Ω, (∀ j s, s ∈ Ioo a b → c.ξ (e j*s+d j) ≠ x) → U.ψ x = 0) ∧
      ∀ j s, s ∈ Ioo a b → wallD c U.ψ (e j*s+d j) = e j * wallD c U.ψ s

/-- Conclusion of the global reflection lemma for a nonsingleton family. -/
def Family.RigidConclusion {ι : Type} [Fintype ι] (F : Family dom p ι) : Prop :=
  Fintype.card ι = 2 ∧ ∃ S : Reflection.Mirror, Reflection.Geometric S p 0 ∧
    ∀ j, j ≠ F.base → F.e j = -1 ∧ ∀ s ∈ Ioo F.a F.b, S.act (c.ξ s) = c.ξ (F.e j*s+F.d j)

end SingleControl.Tied
