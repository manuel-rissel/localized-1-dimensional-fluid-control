module
public import SingleControl.SignedPassiveBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From spatial tiles to a common passive solution for every frozen amplitude -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Cone.Passive
open Planar.WallData (read read_ae)
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {Y : Plane → Plane} {ζ : Plane → ℝ} {M : Scalar Ω →L[ℝ] H Ω}
  {Y₀ : H Ω} {L δ ρ e t : ℝ} {b ψ φ : ℝ → ℝ}
  {A E : Set Plane} {f : Frame L} {c : Arcs (interior A) Γ} {p : Densities c}
  {dom : Domain (interior A) Γ} {a : Setup f c p ψ}

variable {ι : Type} [Fintype ι] {u : ι → ℝ} {g : ι → ℝ → ℝ} {q : ℝ → ℝ}
    {prep : Calibration.Preparation b} {T B B₁ K O R M C d h ℓ : ℝ}
    {gain lo hi τ r : ℝ} {V : Plane → Plane}

open SingleControl.CollarWave (level_trace SpatialTiles)
variable {I : Set ℝ} {J : Inlet.Band p r} {Z : Inlet.Fibre p r → Prop}
  {χ : ℝ → ℝ} {a₀ : Setup f c p φ} {tube : Tube f A E δ}
  {s : Slot} {n : ℕ} {σ : Fin n → Slot} {am : Fin n → ℝ}
  {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)}
  {duration : ℝ}


/-- The time slot only records endpoints here. Its signal is zero.
The actual nonzero-mean shape is carried separately by gamma. -/
def timing (e : ℝ) {ρ : ℝ} (hr : 0 < ρ) : Slot :=
  ⟨0,⟨contDiff_const,by simp,by simp [Pulse.primitive]⟩,0,ρ,hr,e⟩

/-- A single normalized passive family for a mesh, chosen before both
the observation times and the parameters of the compact family. -/
structure TiledSource (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (a₀ : Setup f c p φ) (prep : Calibration.Preparation b)
    (J : Inlet.Band p r) (I : Set ℝ) (Z : Inlet.Fibre p r → Prop)
    (τ T ℓ M gain lo hi B K O : ℝ) (ψ : ℝ → ℝ) where
  χ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ χ
  bound : ∀ t, O * |χ t| ≤ 1
  pos : 0 < T^6*ℓ
  family : SlotFamily dom (change_trace tube dom a₀ (level_trace p smooth)) b (T^6*ℓ)
  tiled : Tiled f A E δ B K a₀.θ J I Z τ T ℓ M gain lo hi (timing 0 pos)
    (family.atTime 0).Q ψ
  all : ∀ (s : Slot), s.r = T^6*ℓ → ∀ d : ℝ, |d| ≤ O →
    IncidentPacket f A E δ B T ℓ s (d • (family.atTime s.stop).Q)

theorem make_source (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (a₀ : Setup f c p φ) (data : PrepBounds f δ a₀.Y prep B₁ O B K)
    (tiles : SpatialTiles f a₀.θ J I Z a₀.Y prep τ T ℓ M gain lo hi B₁ O ψ)
    (hT : T ∈ Ioc (0:ℝ) 1) (hf : ℓ < δ) (hl : ℓ ≤ T^2) :
    Nonempty (TiledSource tube dom a₀ prep J I Z τ T ℓ M gain lo hi B K O ψ) := by
  obtain ⟨ι,_,u,g,κ,χ,ht,hw,hlabel,hκ,hs,hχ,he⟩ := tiles
  let a := change_trace tube dom a₀ (level_trace p hs)
  have hr := mul_pos (pow_pos hT.1 6) hw.width
  obtain ⟨path⟩ := passive_family tube dom a prep.smooth prep.support hr
  have hp (e : ℝ) (d : ℝ) (hd : |d| ≤ max 1 O) :=
    frozen_packet (a := a) data (path.atTime e) tube he hw hT hf hl rfl hd
  refine ⟨⟨χ,hs,hχ,hr,path,?_,?_⟩⟩
  · have h₁ := hp 0 1 (by rw [abs_one]; exact le_max_left _ _)
    have h₀ : frozen 1 g = g := by funext i; rw [frozen,one_smul]
    rw [h₀,one_smul] at h₁
    exact ⟨ι,_,u,g,b,prep,-a₀.Y,_,κ,_,ht,h₁,(path.atTime 0).represents,hlabel,hκ⟩
  intro s hr' d hd
  refine ⟨ι,inferInstance,u,frozen d g,b,prep,K,-a₀.Y,d • (path.atTime s.stop).W,?_,?_⟩
  · rw [hr']
    exact hp s.stop d (hd.trans (le_max_right _ _))
  intro t h
  rw [hr'] at h
  exact (path.atTime s.stop).scaled_represents d h

end SingleControl.Signed
