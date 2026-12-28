module
public import SingleControl.SignedUniform
public import SingleControl.CollarAssemble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The calibrated arclength correction for the same physical operator -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough Planar.ArcControl SingleControl.CollarWave
open SingleControl.Pulse.Cartesian
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {A E Γ S : Set Plane} {dom : Domain (interior A) Γ}
  {c : Arcs (interior A) Γ} {p : Densities c} {Y : H (interior A)}
  {L δ B M T h h₀ C D θ K r R ℓ : ℝ} {f : Frame L}
  {ι : Type} [Fintype ι] {u : ι → ℝ} {a : ι → ℝ → ℝ} {b : ℝ → ℝ}
  {prep : Calibration.Preparation b} {Z : Plane → Plane} {W : Flow}
  {v : Cut.Passage (interior A)} {G : Plane → Plane}
  {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)}
  {n : ℕ} {σ : Fin n → Pulse.Slot} {s : Pulse.Slot}
  {z : ℝ → Scalar (interior A)} {P : Fin n → ℝ → Scalar (interior A)}

variable {ι₀ : Set ℝ} {J : Inlet.Band p r}
    {C₀ : Inlet.Fibre p r → Prop} {τ gain lo hi duration : ℝ} {ψ κ φ : ℝ → ℝ}


/-- Tile and label data for an actual incident slot, with its own
window family and its own temporal shape. -/
def Tiled (f : Frame L) (A' E : Set Plane) (δ B K θ : ℝ) (J : Inlet.Band p r)
    (I : Set ℝ) (C₀ : Inlet.Fibre p r → Prop) (τ T ℓ M gain lo hi : ℝ)
    (s : Pulse.Slot) (z : ℝ → Scalar (interior A')) (ψ : ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (u : ι → ℝ) (a : ι → ℝ → ℝ)
    (b : ℝ → ℝ) (prep : Calibration.Preparation b) (Z : Plane → Plane) (W : Flow)
    (κ φ : ℝ → ℝ) (_ : Calibration.Tiles L ℓ lo hi gain prep u a κ ψ φ),
    Calibration.Packet f A' E δ Z prep B K T ℓ s.r s.stop u a W ∧
    (∀ t ∈ Flux.times s.stop s.r, ⇑(z t) =ᵐ[volume.restrict (interior A')] W t) ∧
    Labels f θ J I C₀ τ T ℓ a κ ∧ (∀ y, |κ y| ≤ M)

theorem Tiled.incident (ht : Tiled f A E δ B K θ J ι₀ C₀ τ T ℓ M gain lo hi s z ψ) :
    IncidentPacket f A E δ B T ℓ s z := by
  obtain ⟨ι,_,u,a,b,prep,Z,W,_,_,_,hw,hz,_⟩ := ht
  exact ⟨ι,_,u,a,b,prep,K,Z,W,hw,hz⟩

theorem tiled_delivery (ex : Execution dom p Y S G v ℓ M duration)
    (hsel : ∀ {ι : Type} {g : ι → ℝ → ℝ} {μ : ℝ → ℝ},
      Labels f θ J ι₀ C₀ τ T ℓ g μ → (∀ y, |μ y| ≤ M) → (∀ y, |f.k y| ≤ M) →
      Calibration.Selection f (closure (interior A)) S G T ℓ (T^6*ℓ) M g μ)
    (hh : 0 < h) (he : ℓ = gain*h) (hf : ∀ y, |f.k y| ≤ M)
    (ht : Tiled f A E δ B K θ J ι₀ C₀ τ T ℓ M gain lo hi s z ψ) :
    ∃ w, Calibration.Delivered f A E δ B M K gain T lo hi h ψ
      (v.operator dom.isOpen (z s.stop)) w := by
  obtain ⟨ι,_,u,a,b,prep,Z,W,κ,φ,g,hw,hz,hl,hκ⟩ := ht
  have hs := hsel hl hκ hf
  rw [fluid_closed hw.tube,← hw.radius] at hs
  exact Calibration.delivery hw hs g hh he ex.step (ex.acts _)
    (hz _ (right_mem_Icc.mpr (sub_le_self _ (sq_nonneg _))))

end SingleControl.Signed
