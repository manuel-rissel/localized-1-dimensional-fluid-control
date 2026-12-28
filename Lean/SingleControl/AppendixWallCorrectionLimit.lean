module
public import SingleControl.AppendixWallCorrectionFinite
public import SingleControl.AppendixWallCorrectionScalar

/-! # Approximating the terminal state of an effective rough trace in the strong velocity norm -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

variable {A Γ E : Set Plane} {T b N K L δ R x y : ℝ} {S : Type} [TopologicalSpace S]
  {a : S → ℝ → ℝ} {g : S → ℝ → Plane → ℝ} {s : Switched.Stream}
  {h : Background (interior A) b T a g} {dom : Domain (interior A) Γ}
  {F : S → Lp (H (interior A)) 2 (time T)} {w : S → Scalar (interior A)}
  {v : H1 (interior A)} {I : S → Inputs (interior A) T}
  {l : VelocityInterpolation (interior A) K} {f : Frame L} {tube : Tube f A E δ}
  {m n : ℕ} {P : Type} [TopologicalSpace P] {φ Q : ℝ → ℝ} {q : Switched.Stream}
  {B : Program P m} {π : S → P} {r ε : ℝ} {hr : 0 < r} {Z : S → X (interior A)}
  {M : Scalar (interior A) →L[ℝ] H (interior A)}

variable {D : P → Correction L T} {J : Set ℝ}

/-- The additive pulse depends on π k alone. Families of data or of
background amplitudes can vary independently over a compact set. -/
def Controlled (dom : Domain (interior A) Γ) (s q : Switched.Stream)
    (a : S → ℝ → ℝ) (π : S → P) (J : Set ℝ) (w : S → Scalar (interior A))
    (F : S → Lp (H (interior A)) 2 (time T)) (Z : S → X (interior A)) (x y : ℝ) : Prop :=
  ∀ ε > 0, ∃ c : P → ℝ → ℝ, Increment T x y ε c ∧
    Cone.Background T T (J ∪ Icc x y) (fun k => a k + c (π k)) ∧
    (∀ k, primitive (a k + c (π k)) T = primitive (a k) T) ∧
    (∀ k t, |primitive (a k + c (π k)) t - primitive (a k) t| < ε) ∧
    ∀ k, Close dom s q (a k + c (π k)) (w k) (F k) (Z k) ε

variable {H₀ : Background (interior A) b T a (fun k t => a k t • q.ψ)}

theorem Ready.controlled [CompactSpace S] [T2Space S] [CompactSpace P] [T2Space P]
    (H : Ready dom H₀ w F (v.val 0) N I)
    (band : CollarWave.Band f (interior A) E δ R) (tube : Tube f A E δ)
    (l : VelocityInterpolation (interior A) K)
    (hc : curlJet (interior A) v.val = 0)
    (hv : ⇑(v.val 0) =ᵐ[volume.restrict (interior A)] fun x => vector (Extension.field s.ψ x))
    (hm : Cone.Passive.Field M (Extension.field s.ψ))
    (hq : f.flux (Extension.field s.ψ) = Q) (hw : ∀ t, q.ψ (f.point t) = φ t)
    (hφ : ContDiff ℝ ∞ φ) (hper : Function.Periodic φ L)
    (hπ : Continuous π) (hd : Continuous D) (he : InCone Q φ D)
    (hoff : ∀ p, ∀ᵐ t ∂time T, t ∉ Ioc x y → D p t = 0)
    (ha : Cone.Background T T J a) (hx : 0 < x) (hxy : x < y) (hy : y < b) (ht : b < T) :
    ∃ Z : S → X (interior A), Continuous Z ∧
      (∀ k, Corrected tube dom l (I k) (D (π k)) (Z k)) ∧ Controlled dom s q a π J w F Z x y := by
  refine (corrected_endpoint tube dom l H.family H.admissible ((hx.trans hxy).trans hy) hy ht
    (D ∘ π) (hd.comp hπ) x).elim ?_
  intro U hU
  have ho : SolvesCorrections tube dom l I (D ∘ π) x y U := hU
  refine ⟨fun k => U (0,k),U.continuous.comp (continuous_const.prodMk continuous_id),
    ho.direct (fun k => hoff (π k)),fun ε hε => ?_⟩
  obtain ⟨c,hc',h₁⟩ := H.realize band hc hv hm hq hw hφ hper hπ hd he ho hx hxy hy ht hε
  have h₂ := hc'.add ha hπ hx (hy.trans ht)
  exact ⟨c,hc',h₂.1,h₂.2.1,h₂.2.2,h₁⟩

end SingleControl.AppendixWall
