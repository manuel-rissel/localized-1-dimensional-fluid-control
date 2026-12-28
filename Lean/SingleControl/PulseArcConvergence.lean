module
public import SingleControl.PulseArcEndpoint

/-! # The pulse estimate without a choice of coordinates for the drift -/

@[expose] public noncomputable section
namespace SingleControl.PulseRestart.Arc
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open SingleControl.ImpulseGeneral SingleControl.ImpulseData
open SingleControl.ImpulseGeneral.ExtensionBounds (jet jet_path)
open Planar.WallData (Wall)
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ} {c : Wall dom}
  {T b d M B δ : ℝ} {q : ℝ → ℝ} {f : Frame c.L} {tube : Tube f A E δ}
  {s : Switched.Stream} {v : H1 (interior A)}
variable {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
variable {u : Series c T b M d q h p}

open SingleControl.AppendixWall (Correction)

/-- All finite problems are solved before moment hypotheses are imposed.
The limiting drift is supplied in ambient L², and the trace in L² of
time and arclength. -/
def PhysicalConclusion (u : Series c T b M d q h p)
    (tube : Tube f A E δ) (hc : c.path = f.point) : Prop :=
    ∃ (s : Switched.Stream) (v : H1 (interior A)) (B : ℝ) (a : Bounds u f s v B)
      (K : ℝ) (l : VelocityInterpolation (interior A) K),
      Planar.WallData.IsPotential dom (Planar.WallData.normal dom s.ψ) v ∧
      (∀ r, Planar.WallData.normal dom s.ψ (f.point r) = q r) ∧
      (∀ n t r, AppendixWall.normalSignal dom s (NormalProfile.amplitude q (u.coefficient n))
        t (f.point r) = u.normal n t r) ∧
      (∀ n i t r, (a.family tube hc).scalar n i t (f.point r) = (u.plan n).scalar i t r) ∧
      (∃ P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T,
        ∃ r : ∀ n, (a.family tube hc).State l (P n) n,
        ∀ n, Realizes ((a.family tube hc).data n) ((a.family tube hc).passive n)
          (u.initial n) (r n)) ∧
      ∀ (η : Type) [Fintype η] (G : Lp (H (interior A)) 2 (time T)) (D : Correction c.L T),
        Physical a tube hc η G D → Terminal a tube hc l LinearMap.id G D

theorem Result.physical {hc : c.path = f.point} (r : Result u tube hc) :
    PhysicalConclusion u tube hc := by
  refine r.elim fun s hs => hs.elim fun v hv => hv.elim fun B hB =>
    hB.elim fun a ha => ha.elim fun K hK => hK.elim fun l h => ?_
  exact ⟨s,v,B,a,K,l,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,fun _ _ _ _ w => w.terminal l⟩

/-- Every sufficiently fine tail admits solutions, with a common terminal
value for every train satisfying the physical test and cell conditions. -/
theorem physical_convergence (u : Series c T b M d q h p)
    (tube : Tube f A E δ) (hc : c.path = f.point) :
    ∀ᶠ k : ℕ in atTop, PhysicalConclusion (u.drop k) tube hc :=
  (u.convergence tube hc).mono fun _ h => h.physical

end SingleControl.PulseRestart.Arc
