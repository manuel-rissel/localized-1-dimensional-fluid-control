module
public import SingleControl.TiedJets
public import SingleControl.SignedRealizationPair

/-! # The physical tied arcs before the curvature test -/

@[expose] public noncomputable section
namespace SingleControl.Tied
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Rigidity SingleControl.Separate
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}

open SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Reversal
open SingleControl.SignedRealization (Law)
variable {I : Law p} {Z : H Ω} {ι : Type} [Fintype ι]

/-- Arclength copies with equality of every admissible physical response. -/
structure Pattern (dom : Domain Ω Γ) (I : Law p) (ι : Type) [Fintype ι] where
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
  trace : ∀ j s, s ∈ Ioo a b → I.φ (e j*s+d j) = e j * I.φ s
  probes : ∀ j s, s ∈ Ioo a b → ∀ k : SignedRealization.Probe I,
    (SignedRealization.V dom p k (e j*s+d j)).1 = e j * (SignedRealization.V dom p k s).1

namespace Pattern
variable {A : Pattern dom I ι} {η : ℝ → ℝ} {u v : Switched.Stream}

theorem first (A : Pattern dom I ι) : Ioo A.a A.b ⊆ Ioo 0 c.L := by
  intro s hs
  simpa only [A.e_base,A.d_base,one_mul,add_zero] using A.inside A.base s hs

/-- The common Dirichlet prescription on the entire wall. -/
def Values (A : Pattern dom I ι) (η : ℝ → ℝ) (u : Switched.Stream) : Prop :=
  (∀ j s, s ∈ Ioo A.a A.b → u.ψ (c.ξ (A.e j*s+A.d j)) = A.e j * η s) ∧
    ∀ x ∈ frontier Ω, (∀ j s, s ∈ Ioo A.a A.b → c.ξ (A.e j*s+A.d j) ≠ x) → u.ψ x = 0

theorem Values.first_value (h : A.Values η u) (s : ℝ) (hs : s ∈ Ioo A.a A.b) :
    u.ψ (c.ξ s) = η s := by
  simpa only [A.e_base,A.d_base,one_mul,add_zero] using h.1 A.base s hs

theorem Values.signed (h : A.Values η u) (j : ι) (s : ℝ) (hs : s ∈ Ioo A.a A.b) :
    u.ψ (c.ξ (A.e j*s+A.d j)) = A.e j * u.ψ (c.ξ s) := by
  rw [h.first_value _ hs,h.1 _ _ hs]

/-- Availability with the normalization needed for both physical fields. -/
def Test (A : Pattern dom I ι) (Z : H Ω) (η : ℝ → ℝ) (u : Switched.Stream) : Prop :=
  A.Values η u ∧ ∃ q : ℝ → ℝ, Available dom c Z I.φ q ∧ Inlet.Trace c q ∧ Weighted p q u ∧
    tsupport q ⊆ Ioo 0 c.L

def Prepared (A : Pattern dom I ι) (Z : H Ω) : Prop :=
  ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo A.a A.b →
    ∃ u, A.Test Z η u

theorem Test.harmonic (h : A.Test Z η u) : u.Harmonic Ω := by
  obtain ⟨_,_,_,_,hw,_⟩ := h
  exact hw.1

theorem Test.inward (h : A.Test Z η u) (hz : ProfileLift p Z)
    (j : ι) (s : ℝ) (hs : s ∈ Ioo A.a A.b) :
    wallD c u.ψ (A.e j*s+A.d j) = A.e j * wallD c u.ψ s := by
  obtain ⟨_,_,hq,ht,hw,hp⟩ := h
  obtain ⟨k,hk⟩ := SignedRealization.available_probe hz hq ht hw hp
  simpa only [hk,tangent_minus] using A.probes j s hs k

theorem Test.bracket {θ : ℝ → ℝ} (h : A.Test Z η u) (h' : A.Test Z θ v) (hz : ProfileLift p Z)
    (j : ι) (s : ℝ) (hs : s ∈ Ioo A.a A.b) :
    wallD c (physicalPoisson u.ψ v.ψ) (A.e j*s+A.d j) =
      A.e j * wallD c (physicalPoisson u.ψ v.ψ) s := by
  obtain ⟨_,_,hq,ht,hw,hp⟩ := h
  obtain ⟨_,_,hr,ht',hw',hp'⟩ := h'
  obtain ⟨k,hk⟩ := SignedRealization.bracket_probe hz hq ht hw hr ht' hw' hp hp'
  simpa only [wallD,map_neg,mul_neg,neg_inj,hk,tangent_Jgrad] using A.probes j s hs k

end Pattern
end SingleControl.Tied
