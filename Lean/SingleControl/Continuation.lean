module

public import SingleControl.Translations
public import Planar.InteriorProof.WallContinuation

/-!
# Harmonic continuation in the equal-sign argument

A local zero extension is needed only in a neighbourhood crossing the wall.
The two applications of distributional uniqueness pass first through that
neighbourhood and then across the whole component of overlap.
-/
@[expose] public noncomputable section

namespace SingleControl.Rigidity
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl Planar.Interior SingleControl.Inlet
open scoped Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {U : Set Plane} {f : Plane → ℝ}

/-- A local distributional zero extension across a wall arc. No identity
in an interior open set is included among these hypotheses. -/
def ThroughWall (U : Set Plane) (f : Plane → ℝ) : Prop :=
  ∃ D E : Set Plane, IsOpen D ∧ IsPreconnected D ∧ (D ∩ U).Nonempty ∧
    IsOpen E ∧ E.Nonempty ∧ E ⊆ D ∧ ∃ g : Plane → ℝ, LocallyIntegrable g ∧
    WeakHarmonic D g ∧ EqOn g 0 E ∧ EqOn g f (D ∩ U)

theorem ThroughWall.zero (h : ThroughWall U f)
    (hu : IsOpen U) (hc : IsPreconnected U) (hf : Continuous f) (hh : WeakHarmonic U f) :
    EqOn f 0 U := by
  obtain ⟨D,E,hd,hcD,hne,he,he',hs,g,hg,hg',hz,heq⟩ := h
  have h₁ := hg'.unique hg hd hcD he he' hs
    (ae_of_all _ (fun _ ht => hz ht))
  have h₂ := hh.unique hf.locallyIntegrable hu hc (hd.inter hu) hne inter_subset_right (by
    filter_upwards [h₁] with y hy h
    exact (heq h).symm.trans (hy h.1))
  have hae : f =ᵐ[volume.restrict U] 0 := (ae_restrict_iff' hu.measurableSet).mpr h₂
  exact Measure.eqOn_of_ae_eq hae hf.continuousOn continuousOn_const
    (by rw [hu.interior_eq]; exact subset_closure)

/-- Only the weak harmonicity and the boundary extension across one
arc must be verified for a proposed Cauchy difference. -/
structure Cauchy (U : Set Plane) (f : Plane → ℝ) : Prop where
  harmonic : WeakHarmonic U f
  across : ThroughWall U f

theorem Cauchy.eqOn {g : Plane → ℝ} (h : Cauchy U (f - g))
    (hu : IsOpen U) (hc : IsPreconnected U) (hf : Continuous f) (hg : Continuous g) :
    EqOn f g U := by
  intro x hx
  exact sub_eq_zero.mp (h.across.zero hu hc (hf.sub hg) h.harmonic hx)

/-- Two nonnegative tests with disjoint boundary supports suffice to
exclude a component ending inside the fluid. -/
theorem by_two_probes (p : Densities c) (d : Domain Ω Γ)
    {S : Plane → Plane} (hs : Continuous S) {x : Plane} (hx : x ∈ Ω ∩ S ⁻¹' Ω)
    {g h : Plane → ℝ} (hg : Continuous g) (hh : Continuous h)
    (hpg : ∀ z ∈ Ω, 0 < g z) (hph : ∀ z ∈ Ω, 0 < h z)
    (hdis : ∀ z ∈ frontier Ω, g z * h z = 0)
    (cg : Cauchy (connectedComponentIn (Ω ∩ S ⁻¹' Ω) x) (g ∘ S - g))
    (ch : Cauchy (connectedComponentIn (Ω ∩ S ⁻¹' Ω) x) (h ∘ S - h))
    {ψ : Plane → ℝ} (hp : Continuous ψ) {r : ℝ}
    (cp : Cauchy (connectedComponentIn (Ω ∩ S ⁻¹' Ω) x) (ψ ∘ S - fun z => ψ z + r))
    (hder : ∀ y ∈ Ioo (0:ℝ) c.L, deriv (ψ ∘ c.ξ) y = -p.u y)
    {a b : ℝ} (ha : a ∈ Ioo 0 c.L) (hb : b ∈ Ioo 0 c.L)
    (hm : S (c.ξ a) = c.ξ b) : a = b := by
  have ho : IsOpen (connectedComponentIn (Ω ∩ S ⁻¹' Ω) x) :=
    (d.isOpen.inter (d.isOpen.preimage hs)).connectedComponentIn
  refine no_tied_arcs p d hs hx ?_ hp
    (cp.eqOn ho isPreconnected_connectedComponentIn (hp.comp hs) (hp.add continuous_const))
    hder ha hb hm
  intro z hz
  rcases mul_eq_zero.mp (hdis z hz) with h₁|h₂
  · exact ⟨g,hg,hpg,h₁,cg.eqOn ho isPreconnected_connectedComponentIn (hg.comp hs) hg⟩
  · exact ⟨h,hh,hph,h₂,ch.eqOn ho isPreconnected_connectedComponentIn (hh.comp hs) hh⟩

end SingleControl.Rigidity
