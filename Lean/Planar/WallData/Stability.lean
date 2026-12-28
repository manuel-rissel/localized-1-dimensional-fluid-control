module

public import Planar.WallData.Control

/-! # Existence, uniqueness and strong continuity in Lemma A.2 -/

@[expose] public noncomputable section
namespace Planar.WallData
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Planar.FreeControl
open scoped ENNReal
variable {dom : Domain Ω Γ} {ν T t : ℝ} {F : ℝ → H Ω}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {Q : Type*} [TopologicalSpace Q] {P : Type*} [TopologicalSpace P]

variable {ψ : Plane → ℝ}
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

open Planar.ArcControl
variable {x : Plane} {f g q : Plane → ℝ}

open Metric
variable {c : Wall dom}

variable {N φ : Q → ℝ → Plane → ℝ}

variable {z₀ : Scalar Ω} {z : ℝ → Scalar Ω} {W : ℝ → H Ω} {u : ℝ → H1 Ω}
  {ι : Type*} {l : Filter ι} {p : Q} {p' : ι → Q}
  {z₀' : ι → Scalar Ω} {F' W' : ι → ℝ → H Ω} {z' : ι → ℝ → Scalar Ω}
  {u' : ι → ℝ → H1 Ω}

theorem Controls.exists_solution (h : Controls c T N φ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (p : Q) (z₀ : Scalar Ω) :
    ∃ z W u, Solution dom ν T F (N p) (φ p) z₀ z W u := by
  obtain ⟨_,hd⟩ := h.lift
  exact (hd p).exists_solution hν hT hf z₀

theorem Controls.unique (h : Controls c T N φ) (hν : 0 < ν) (hT : 0 ≤ T)
    (r : Solution dom ν T F (N p) (φ p) z₀ z W u)
    {y : ℝ → Scalar Ω} {V : ℝ → H Ω} {v : ℝ → H1 Ω}
    (s : Solution dom ν T F (N p) (φ p) z₀ y V v) :
    EqOn z y (Icc 0 T) ∧ W =ᵐ[τ] V ∧ EqOn u v (Icc 0 T) := by
  obtain ⟨_,hd⟩ := h.lift
  exact (hd p).unique hν hT r s

/-- The full stability assertion of Lemma A.2. Initial vorticities
may be arbitrary L² data. The force is the total volume force. -/
theorem Controls.tendsto (h : Controls c T N φ) (hp : Tendsto p' l (𝓝 p))
    (hν : 0 < ν) (hT : 0 ≤ T) (hf : MemLp F 2 τ) (hf' : ∀ i, MemLp (F' i) 2 τ)
    (r : Solution dom ν T F (N p) (φ p) z₀ z W u)
    (r' : ∀ i, Solution dom ν T (F' i) (N (p' i)) (φ (p' i)) (z₀' i) (z' i) (W' i) (u' i))
    (hz : Tendsto z₀' l (𝓝 z₀)) (hF : L2limit T l F' F) :
    TendstoUniformlyOn z' z l (Icc 0 T) ∧ L2limit T l z' z ∧ L2limit T l W' W ∧
      TendstoUniformlyOn u' u l (Icc 0 T) := by
  obtain ⟨d,hd⟩ := h.lift
  obtain ⟨hz',hg,hu⟩ := Fields.Solves.tendsto (d.family dom T) hp hν hT hf hf'
    ((hd p).lift r) (fun i => (hd (p' i)).lift (r' i)) hz hF
  exact ⟨hz',l2_uniform r.continuous (fun i => (r' i).continuous) hz',hg,
    (hu.congr (Eventually.of_forall fun i => ((hd _).recover (r' i)).symm)).congr_right
      ((hd _).recover r).symm⟩

/-- Parametric form of the controlled evolution in Ω. A time translation
reduces the initial instant to zero. Q can be an arbitrary topological
space of wall data, with no bound or smallness assumption. -/
theorem lemma_A_2 (h : Controls c T N φ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (p : Q) (z₀ : Scalar Ω) :
    (∃ z W u, Solution dom ν T F (N p) (φ p) z₀ z W u) ∧
    ∀ z W u, Solution dom ν T F (N p) (φ p) z₀ z W u →
      (∀ y V v, Solution dom ν T F (N p) (φ p) z₀ y V v →
        EqOn z y (Icc 0 T) ∧ W =ᵐ[τ] V ∧ EqOn u v (Icc 0 T)) ∧
      ∀ (p' : ι → Q) (z₀' : ι → Scalar Ω) (F' : ι → ℝ → H Ω)
        (z' : ι → ℝ → Scalar Ω) (W' : ι → ℝ → H Ω) (u' : ι → ℝ → H1 Ω),
        (∀ i, MemLp (F' i) 2 τ) →
        (∀ i, Solution dom ν T (F' i) (N (p' i)) (φ (p' i)) (z₀' i) (z' i) (W' i) (u' i)) →
        Tendsto p' l (𝓝 p) → Tendsto z₀' l (𝓝 z₀) → L2limit T l F' F →
        TendstoUniformlyOn z' z l (Icc 0 T) ∧ L2limit T l z' z ∧ L2limit T l W' W ∧
          TendstoUniformlyOn u' u l (Icc 0 T) :=
  ⟨h.exists_solution hν hT hf p z₀,fun _ _ _ r =>
    ⟨fun _ _ _ s => h.unique hν hT.le r s,
      fun _ _ _ _ _ _ hg s hp hz he => h.tendsto hp hν hT.le hf hg r s hz he⟩⟩

end Planar.WallData
