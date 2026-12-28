module
public import SingleControl.AppendixWallCorrection

/-! # Approximation with the same scalar coefficient in the two boundary traces -/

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

def Close (dom : Domain (interior A) Γ) (s q : Switched.Stream)
    (a : ℝ → ℝ) (w : Scalar (interior A)) (F : Lp (H (interior A)) 2 (time T))
    (z : X (interior A)) (ε : ℝ) : Prop :=
  let sol := Planar.WallData.Solution dom 1 T F (normalSignal dom s a) (fun t => a t • q.ψ) w
  (∃ W D u, sol W D u) ∧ ∀ W D u, sol W D u →
    ‖reconstruction dom.curl_bijective (W T) - z‖ < ε

theorem Approximates.close {d : ListData m} {a : ℝ → ℝ}
    {w : Scalar (interior A)} {F : Lp (H (interior A)) 2 (time T)} {z z' : X (interior A)}
    (h : Approximates dom s (fun _ => q) d x r hr n a (fun t => a t • q.ψ) w F z (ε/2))
    (hz : ‖z-z'‖ < ε/2) :
    Close dom s q (a + train (d.slots (n := n) x r hr)) w F z' ε := by
  let p := d.slots (n := n) x r hr
  have eq := funext (same_profile p a q)
  unfold Approximates at h
  dsimp only at h
  rw [eq] at h
  refine ⟨h.1,fun W D u H => ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ z _).trans_lt
    ((add_lt_add (h.2 _ _ _ H) hz).trans_eq (add_halves ε))

def Increment (T x y ε : ℝ) (c : P → ℝ → ℝ) : Prop :=
  (∀ i, Continuous (fun z : P × ℝ => iteratedDeriv i (c z.1) z.2)) ∧
  ∀ p, ContDiff ℝ ∞ (c p) ∧ tsupport (c p) ⊆ Icc x y ∧
    primitive (c p) T = 0 ∧ ∀ t, |primitive (c p) t| < ε

theorem Schedule.increment (h : Schedule B x y r hr n ε) (ht : y ≤ T) :
    Increment T x y ε (B.signals n x r hr) := by
  refine ⟨h.1,fun p => ?_⟩
  have hp := (h.2.2 p).1
  exact ⟨hp.control.smooth,(h.2.2 p).2.1,
    hp.primitive_off (fun i hi => (hp.inside i hi).2.not_ge ht),(h.2.2 p).2.2.2.2⟩

end SingleControl.AppendixWall
