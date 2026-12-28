module
public import SingleControl.MeshPrior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Strong vorticity through an entire pre-jump interval -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d s e w η ε : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

open SingleControl.Pulse.Cartesian hiding recover
open scoped InnerProductSpace
variable {R : ℝ} {l : VelocityInterpolation Ω R}
  {M : ℝ → Scalar Ω →L[ℝ] H Ω} {P : V Ω T →L[ℝ] Load Ω T}
  {u v : ℝ → X Ω} {U W : ℝ → H Ω} {D₀ : Load Ω T} {y : H Ω}

open SingleControl.Pulse.Cartesian.SlotEnergy
variable {r : Fin n → Scalar Ω} {i : Fin n}
  {σ : Fin n → Pulse.Slot} {γ h Δ : ℝ} {D₁ : Fin n → ℝ → Scalar Ω}

open Planar.WallData (read)
variable {A₀ A₁ : ℝ → ℝ} {ζ₀ ζ₁ : Plane → ℝ}

/-- The second amplitude may differ from one pulse to the next. -/
def OnPair (c : Arcs Ω Γ) (g : Signals c T) (σ : Fin n → Pulse.Slot)
    (i : Fin n) (d : ℝ) (ζ₀ ζ₁ : Plane → ℝ) (A₀ A₁ : ℝ → ℝ) :=
  ∀ s, Prior σ i s d → ∀ᵐ t ∂volume.restrict (Icc s (σ i).stop),
    ⇑(g t) =ᵐ[Cone.Inlet.ds c] fun y => A₀ t * ζ₀ (c.ξ y) + A₁ t * ζ₁ (c.ξ y)

theorem Before.physical (b : Before dom Y 0 (recover dom z) f α g Q (ends σ) r U i)
    (hs : History.Started Finset.univ (begins σ) (ends σ) γ h T)
    (hm : StrictMono (ends σ)) (hY : ProfileLift p Y) (hc : Continuous α)
    (ha : ContDiff ℝ ∞ A₀) (hb : ContDiff ℝ ∞ A₁)
    (h₀ : ContDiff ℝ ∞ ζ₀) (h₁ : ContDiff ℝ ∞ ζ₁)
    (ho : OnWall c ζ₀) (hu : OnWall c ζ₁)
    (hg : OnPair c g σ i (γ*h) ζ₀ ζ₁ A₀ A₁) :
    ∃ s z' W G P, Prior σ i s (γ*h) ∧
    TwoLift.Motion dom Y ((σ i).stop-s) z' (fun t => f (s+t)) (fun t => α (s+t))
      (fun t => A₀ (s+t)) (fun t => A₁ (s+t))
      (read dom h₀.continuous) (read dom h₁.continuous)
      (read dom (smooth_gradient h₀).continuous) (read dom (smooth_gradient h₁).continuous)
      W G P ∧ W ((σ i).stop-s) = r i ∧
      ∀ t ∈ Ico s (σ i).stop, vorticity Ω U t = W (t-s) := by
  obtain ⟨s,z',V,hp,hl,hpath,he,hw⟩ := b.prior hs hm
  obtain ⟨W,G,P,hW,hW'⟩ := hpath.curl hY hl hc (ha.comp (contDiff_const.add contDiff_id))
    (hb.comp (contDiff_const.add contDiff_id)) h₀ h₁ ho hu
    ((EnergyVelocity.restart_measure s (σ i).stop).quasiMeasurePreserving.ae (hg s hp))
  refine ⟨s,z',W,G,P,hp,hW,?_,?_⟩
  · exact (hW' _ (right_mem_Icc.mpr hl.le)).symm.trans (vorticity_recovered dom he)
  intro t ht
  have hu' : vorticity Ω U t = vorticity Ω V t := by rw [vorticity,vorticity,hw ht]
  exact hu'.trans (hW' t (Ico_subset_Icc_self ht))

end SingleControl.Mesh
