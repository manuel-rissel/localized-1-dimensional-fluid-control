module

public import Planar.WallData.Stability
public import SingleControl.VariableTime

/-! # Joint continuity for varying physical wall data at positive viscosity -/

@[expose] public noncomputable section
namespace Planar.WallData
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}

open Planar.FreeControl
open scoped ENNReal
variable {dom : Domain Ω Γ} {ν T t : ℝ} {F : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {Q : Type*} [TopologicalSpace Q] {P : Type*} [TopologicalSpace P]

variable {ψ : Plane → ℝ}

open Planar.ArcControl
variable {x : Plane} {f g q : Plane → ℝ}

open Metric
variable {c : Wall dom}

variable {N φ : Q → ℝ → Plane → ℝ}

variable {z₀ : Scalar Ω} {z : ℝ → Scalar Ω} {W : ℝ → H Ω} {u : ℝ → H1 Ω}
  {ι : Type*} {l : Filter ι} {p : Q} {p' : ι → Q}
  {z₀' : ι → Scalar Ω} {F' W' : ι → ℝ → H Ω} {z' : ι → ℝ → Scalar Ω}
  {u' : ι → ℝ → H1 Ω}

variable {ν' : ι → ℝ}

theorem Controls.joint (hv : Tendsto ν' l (𝓝 ν)) (h : Controls c T N φ) (hp : Tendsto p' l (𝓝 p))
    (hν : 0 < ν) (hT : 0 < T) (hf : MemLp F 2 τ) (hf' : ∀ i, MemLp (F' i) 2 τ)
    (r : Solution dom ν T F (N p) (φ p) z₀ z W u)
    (r' : ∀ i, Solution dom (ν' i) T (F' i) (N (p' i)) (φ (p' i)) (z₀' i) (z' i) (W' i) (u' i))
    (hz : Tendsto z₀' l (𝓝 z₀)) (hF : L2limit T l F' F) :
    TendstoUniformlyOn z' z l (Icc 0 T) ∧ L2limit T l z' z ∧ L2limit T l W' W ∧
      TendstoUniformlyOn u' u l (Icc 0 T) ∧ Fields.DerivativeLimit T l z' z := by
  obtain ⟨d,hd⟩ := h.lift
  obtain ⟨hz',hg,hu⟩ := Fields.Solves.vary hv (d.family dom T) hp hν hT.le hf hf'
    ((hd p).lift r) (fun i => (hd (p' i)).lift (r' i)) hz hF
  exact ⟨hz',l2_uniform r.continuous (fun i => (r' i).continuous) hz',hg,
    (hu.congr (Eventually.of_forall fun i => ((hd _).recover (r' i)).symm)).congr_right
      ((hd _).recover r).symm,
    Fields.Solves.vary_derivative hv (d.family dom T) hp hν hT hf hf' ((hd p).lift r)
      (fun i => (hd (p' i)).lift (r' i)) hz hF⟩

end Planar.WallData

