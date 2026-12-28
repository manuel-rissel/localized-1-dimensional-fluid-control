module

public import SingleControl.CollarLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Calibrated spatial packet data in the actual global frame
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Set ℝ} {F : Finset (Separate.Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {q : Window B U u} {e : Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}

variable {H₀ : Set ℝ} {V₀ : ℝ}

variable {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)} {J : Plane → Prop}

variable {r₀ : ℝ} {o : Signed.OutsideData m q e a r₀}

variable {ξ H₁ : ℝ}

variable {ι : Type} {A₀ : ι → ℝ → ℝ} {μ₀ : ℝ → ℝ} {C₀ : Inlet.Fibre p t → Prop}


variable {ψ φ : ℝ → ℝ}

variable {b₁ : ℝ → ℝ} {p₁ : Calibration.Preparation b₁}
  {r₁ R₁ gain B₁ B₂ O : ℝ} {V : Plane → Plane}

/-- The level multiplier, its spatial realization across all branches,
and the prescribed height labels on each one. The common amplitude
bound O controls every permitted temporal modulation. -/
def SpatialTiles (f : Frame L) (θ : ℝ) (B : Inlet.Band p t) (K : Set ℝ)
    (C₀ : Inlet.Fibre p t → Prop) (V : Plane → Plane) (p₁ : Calibration.Preparation b₁)
    (τ T h H₁ gain r₁ R₁ B₁ O : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι → ℝ) (g : ι → ℝ → ℝ) (κ χ : ℝ → ℝ)
    (_ : Calibration.Tiles L h r₁ R₁ gain p₁ v g κ ψ (fullTrace f θ p.u)),
      Calibration.Windows L h B₁ (f.flux (-V)) v g ∧
      Labels f θ B K C₀ τ T h g κ ∧ (∀ s, |κ s| ≤ H₁) ∧
      ContDiff ℝ ∞ χ ∧ (∀ t, O * |χ t| ≤ 1) ∧
      fullTrace f θ (fun s => p.u s * χ (p.u s)) = Calibration.wall g

theorem level_trace (p : Densities c) {χ : ℝ → ℝ} (hs : ContDiff ℝ ∞ χ) :
    Inlet.Trace c (fun s => p.u s * χ (p.u s)) :=
  ⟨p.smooth_u.mul (hs.comp p.smooth_u),fun s hs => by rw [p.in_off s hs,zero_mul]⟩

theorem windows_mono [Fintype ι] {v : ι → ℝ}
    (w : Calibration.Windows L h B₁ φ v A₀) (hb : B₁ ≤ B₂) :
    Calibration.Windows L h B₂ φ v A₀ := by
  exact ⟨w.period,w.width,w.nn.trans hb,w.smooth,w.periodic,w.unique,
    fun i => (w.level i).trans hb,
    fun i s hs => (w.close i s hs).trans (mul_le_mul_of_nonneg_right hb w.width.le),
    fun i s => (w.amplitude i s).trans hb,
    fun i s => (w.slope i s).trans (div_le_div_of_nonneg_right hb w.width.le),
    fun i s => (w.curvature i s).trans (div_le_div_of_nonneg_right hb (sq_nonneg _))⟩

theorem SpatialTiles.enlarge (w : SpatialTiles f θ B K C₀ V p₁ τ T h H₁ gain r₁ R₁ B₁ O ψ)
    (hb : B₁ ≤ B₂) : SpatialTiles f θ B K C₀ V p₁ τ T h H₁ gain r₁ R₁ B₂ O ψ := by
  obtain ⟨ι,_,v,g,κ,χ,w₀,w₁,hw⟩ := w
  exact ⟨ι,_,v,g,κ,χ,w₀,windows_mono w₁ hb,hw⟩

end SingleControl.CollarWave
