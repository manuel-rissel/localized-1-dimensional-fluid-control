module
public import SingleControl.SeparateLevels
public import SingleControl.SeparateComponents
public import SingleControl.SeparateCollarJet

/-! # Physical wall measurements of a level family and disjoint pairs -/
@[expose] public noncomputable section
namespace SingleControl.Separate
open Set Filter LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Inlet SingleControl.Inlet.Band SingleControl.Rigidity
open FlowAnalysis.PlanarHarmonic
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {I : Set ℝ}
    {S : Level I → Plane → ℝ} {a b d s : ℝ} {ψ : Plane → ℝ}

/-- No signed single fields are in this list. Only brackets with
disjoint height supports will enter the curvature argument. -/
inductive Probe (I : Set ℝ) where
  | single (q : Level I)
  | bracket (q r : Level I) (h : Disjoint (tsupport q.q) (tsupport r.q))

namespace Probe

/-- The sign of the second expression is verified against the
Cartesian commutator in the physical realization lemma. -/
def field (S : Level I → Plane → ℝ) : Probe I → Plane → Vec
  | .single q => -Jgrad (S q)
  | .bracket q r _ => Jgrad (physicalPoisson (S q) (S r))

def wall (c : Arcs Ω Γ) (S : Level I → Plane → ℝ) (k : Probe I) :=
  components c (field S k)

theorem continuous (c : Arcs Ω Γ) (hs : ∀ q, ContDiff ℝ ∞ (S q)) (k : Probe I) :
    Continuous (wall c S k) := by
  apply components_continuous
  cases k with
  | single q => exact (Jgrad_continuous (hs q)).neg
  | bracket q r _ => exact Jgrad_continuous (poisson_smooth (hs q) (hs r))

/-- The dynamic input required to use a bracket is availability of
both signs of each trace before weighting, together with the usual support conditions. -/
def permitted (p : Densities c) (A : Set (ℝ → ℝ)) : Probe I → Prop
  | .single q => tsupport q.q ⊆ Ioi 0
  | .bracket q r _ =>
      (q.signal p ∈ A ∧ -q.signal p ∈ A ∧ HasCompactSupport (q.signal p) ∧
        ContDiff ℝ ∞ (q.signal p) ∧ tsupport (q.signal p) ⊆ Ioo 0 c.L) ∧
      (r.signal p ∈ A ∧ -r.signal p ∈ A ∧ HasCompactSupport (r.signal p) ∧
        ContDiff ℝ ∞ (r.signal p) ∧ tsupport (r.signal p) ⊆ Ioo 0 c.L)

theorem permitted_of_signals {A : Set (ℝ → ℝ)} (hI : I ⊆ Ioi 0)
    (ha : ∀ q : Level I, q.signal p ∈ A ∧ -q.signal p ∈ A) (k : Probe I) : permitted p A k := by
  cases k with
  | single q => exact q.localizes.trans hI
  | bracket q r _ =>
    exact ⟨⟨(ha q).1,(ha q).2,q.signal_compact p,q.signal_smooth p,q.signal_inlet p hI⟩,
      ⟨(ha r).1,(ha r).2,r.signal_compact p,r.signal_smooth p,r.signal_inlet p hI⟩⟩

end Probe

theorem parallel_stream
    (h : Parallel p (tangentialY c ψ) (Probe.wall c S) a b d) (hs : s ∈ Ioo a b) :
    fderiv ℝ ψ (c.ξ (s+d)) ((inlet c).normal (s+d)) =
      fderiv ℝ ψ (c.ξ s) ((inlet c).normal s) := by
  simpa only [tangentialY,components_neg,tangent_Jgrad,neg_inj] using h.tangential s hs

theorem parallel_normal
    (h : Parallel p (tangentialY c ψ) (Probe.wall c S) a b d) (hs : s ∈ Ioo a b)
    (q : Level I) :
    fderiv ℝ (S q) (c.ξ (s+d)) ((inlet c).normal (s+d)) =
      fderiv ℝ (S q) (c.ξ s) ((inlet c).normal s) := by
  simpa only [Probe.wall,Probe.field,components_neg,tangent_Jgrad,neg_inj] using
    congrArg Prod.fst (h.probes s hs (.single q))

theorem parallel_bracket
    (h : Parallel p (tangentialY c ψ) (Probe.wall c S) a b d) (hs : s ∈ Ioo a b)
    {q r : Level I} (hqr : Disjoint (tsupport q.q) (tsupport r.q)) :
    wallD c (physicalPoisson (S q) (S r)) (s+d) =
      wallD c (physicalPoisson (S q) (S r)) s := by
  simp only [wallD,map_neg,neg_inj]
  simpa only [Probe.wall,Probe.field,tangent_Jgrad] using
    congrArg Prod.fst (h.probes s hs (.bracket q r hqr))

theorem parallel_values
    (h : Parallel p (tangentialY c ψ) (Probe.wall c S) a b d) (hs : s ∈ Ioo a b)
    (vals : ∀ q z, z ∈ Ioo 0 c.L → S q (c.ξ z) = q.data p z) (q : Level I) :
    S q (c.ξ (s+d)) = S q (c.ξ s) := by
  rw [vals q _ (h.shifted _ hs),vals q _ (h.inside hs),Level.data,Level.data,h.heights s hs]

theorem parallel_cauchy
    (h : Parallel p (tangentialY c ψ) (Probe.wall c S) a b d) (hs : s ∈ Ioo a b)
    (vals : ∀ q z, z ∈ Ioo 0 c.L → S q (c.ξ z) = q.data p z) (q : Level I) :
    ∀ᶠ z in 𝓝 s, S q (c.ξ (z+d)) = S q (c.ξ z) ∧ wallD c (S q) (z+d) = wallD c (S q) z := by
  filter_upwards [isOpen_Ioo.mem_nhds hs] with z hz
  exact ⟨parallel_values h hz vals q,by simp only [wallD,map_neg,parallel_normal h hz q]⟩

end SingleControl.Separate
