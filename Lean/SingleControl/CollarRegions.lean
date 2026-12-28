module

public import SingleControl.CollarLengths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The arclength cells at one common level grid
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

open Signed MeasureTheory
variable {χ : ℝ → ℝ} {k : ℤ} {K₀ : Set ℝ}

def cellRegion (θ : ℝ) (B : Inlet.Band p t) (h : ℝ) (i : Inlet.Fibre p t) (k : ℤ) :=
  Aligned.branch θ B i '' meshCell h k

def cellCenter (θ : ℝ) (B : Inlet.Band p t) (h : ℝ) (i : Inlet.Fibre p t) (k : ℤ) :=
  Aligned.branch θ B i (meshLevel h k)

def cellSlope (f : Frame L) (θ : ℝ) (B : Inlet.Band p t) (h : ℝ) (i : Inlet.Fibre p t) (k : ℤ) :=
  |deriv (fullTrace f θ p.u) (cellCenter θ B h i k)|

def cellWindow (f : Frame L) (θ : ℝ) (p : Densities c) (χ : ℝ → ℝ)
    (h : ℝ) (k : ℤ) (s : ℝ) :=
  tileWindow χ h (meshLevel h k) (fullTrace f θ p.u s)

theorem cell_measured (B : Inlet.Band p t) (i : Inlet.Fibre p t) (θ : ℝ)
    (ht : meshCell h k ⊆ Ioo B.low B.high) : MeasurableSet (cellRegion θ B h i k) :=
  branch_measured B i ht θ measurableSet_Ico

end SingleControl.CollarWave
