module
public import SingleControl.AppendixWallCorrectionMap
public import SingleControl.AppendixWallCorrectionPhysical

/-! # Uniform approximation of corrected paths on arbitrary compact parameter spaces -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

variable {A Γ E : Set Plane} {T b N K L δ R x y : ℝ} {S : Type} [TopologicalSpace S]
  {a : S → ℝ → ℝ} {g : S → ℝ → Plane → ℝ} {s : Switched.Stream}
  {dom : Domain (interior A) Γ}
  {F : S → Lp (H (interior A)) 2 (time T)} {w : S → Scalar (interior A)}
  {v : H1 (interior A)} {I : S → Inputs (interior A) T}
  {l : VelocityInterpolation (interior A) K} {f : Frame L} {tube : Tube f A E δ}
  {m n : ℕ} {P : Type} [TopologicalSpace P] {φ Q : ℝ → ℝ} {q : Switched.Stream}
  {B : Program P m} {π : S → P} {r ε : ℝ} {hr : 0 < r} {Z : S → X (interior A)}
  {M : Scalar (interior A) →L[ℝ] H (interior A)}

variable {D : P → Correction L T} {U : C(Correction L T × S,X (interior A))}
  {h : Background (interior A) b T a (fun k t => a k t • q.ψ)}

theorem Ready.realize [CompactSpace S] [T2Space S] [CompactSpace P] [T2Space P]
    (H : Ready dom h w F (v.val 0) N I)
    (band : CollarWave.Band f (interior A) E δ R)
    (hc : curlJet (interior A) v.val = 0)
    (hv : ⇑(v.val 0) =ᵐ[volume.restrict (interior A)] fun x => vector (Extension.field s.ψ x))
    (hm : Cone.Passive.Field M (Extension.field s.ψ))
    (hq : f.flux (Extension.field s.ψ) = Q) (hw : ∀ t, q.ψ (f.point t) = φ t)
    (hφ : ContDiff ℝ ∞ φ) (hper : Function.Periodic φ L)
    (hπ : Continuous π) (hd : Continuous D) (he : InCone Q φ D)
    (ho : SolvesCorrections tube dom l I (D ∘ π) x y U)
    (hx : 0 < x) (hxy : x < y) (hy : y < b) (ht : b < T) (hε : 0 < ε) :
    ∃ c : P → ℝ → ℝ, Increment T x y ε c ∧
      ∀ k, Close dom s q (a k + c (π k)) (w k) (F k) (U (0,k)) ε := by
  obtain ⟨m,B,Z,hB,hZ,hz,hu⟩ := ho.targets hq hπ hd he (half_pos hε)
  have hh := H.convergence (q := fun _ => q) (χ := fun _ => φ) (B := B) tube hc hv hm
    (fun _ => hw) (fun _ => hφ) (fun _ => hper)
    (fun k => packets band tube dom hm (fun _ => hφ) (fun _ => hper) (B.data (π k)))
    hB hπ hx.le ((hx.trans hxy).trans hy) hy ht (half_pos hε) l hZ hz
  obtain ⟨n,hn,heq,hs,hlim⟩ := (fine_counts hxy _ ((schedule (y := y) B hx.le hε).and hh)).exists
  exact ⟨B.signals n x _ hn,(hs hn n heq).increment (hy.trans ht).le,
    fun k => (hlim hn n heq k).close (hu k)⟩

end SingleControl.AppendixWall
