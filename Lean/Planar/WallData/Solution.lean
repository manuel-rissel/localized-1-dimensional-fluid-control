module

public import Planar.WallData.Curl

/-! # The inhomogeneous solution with intrinsic wall traces -/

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

variable {z₀ : Scalar Ω} {z y : ℝ → Scalar Ω} {W V : ℝ → H Ω}
  {u v : ℝ → H1 Ω} {N φ : ℝ → Plane → ℝ}

/-- Dirichlet trace in H¹ by subtraction of any smooth extension.
The choice in this existential has no effect on the relation. -/
def HasTrace (dom : Domain Ω Γ) (φ : Plane → ℝ) (w : Scalar Ω) (G : H Ω) : Prop :=
  ∃ (g : Plane → ℝ) (h : ContDiff ℝ ∞ g), EqOn g φ (frontier Ω) ∧
    DirichletGraph (w-read dom h.continuous) (G-read dom (smooth_gradient h).continuous)

theorem trace_iff (dom : Domain Ω Γ) (h : ContDiff ℝ ∞ g) (he : EqOn g q (frontier Ω))
    (w : Scalar Ω) (G : H Ω) :
    HasTrace dom q w G ↔
      DirichletGraph (w-read dom h.continuous) (G-read dom (smooth_gradient h).continuous) := by
  refine ⟨?_,fun hg => ⟨g,h,he,hg⟩⟩
  rintro ⟨f,hf,ha,hb⟩
  exact trace_change dom hf h (ha.trans he.symm) hb

/-- Solution of (3.2), (3.4) with normal trace N and scalar trace φ.
Time starts at zero. F is the total force, including any interior control.
Neither trace is required of the initial L² vorticity. -/
structure Solution (dom : Domain Ω Γ) (ν T : ℝ) (F : ℝ → H Ω) (N φ : ℝ → Plane → ℝ)
    (z₀ : Scalar Ω) (z : ℝ → Scalar Ω) (W : ℝ → H Ω) (u : ℝ → H1 Ω) : Prop where
  initial : z 0 = z₀
  continuous : ContinuousOn z (Icc 0 T)
  velocity : ContinuousOn u (Icc 0 T)
  dissipation : MemLp W 2 (volume.restrict (Icc (0:ℝ) T))
  curl : ∀ t ∈ Icc 0 T, IsCurl (u t) (z t)
  normal : ∀ t ∈ Icc 0 T, Prescribed dom (N t) (u t)
  trace : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), HasTrace dom (φ t) (z t) (W t)
  transport : ∃ B : ℝ → H Ω,
    (∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), ∀ᵐ x ∂volume.restrict Ω,
      B t x = z t x • (u t).val 0 x) ∧
    MemLp (fun r => B r - ν • W r + turnField Ω (F r)) 2 (volume.restrict (Icc (0:ℝ) T)) ∧
    WeakFlux T z (fun r => B r - ν • W r + turnField Ω (F r))

namespace Data
variable {d : Data Q} {p : Q}

/-- Realization of the two boundary prescriptions. Only equality on
the actual wall enters. -/
structure Realizes (d : Data Q) (dom : Domain Ω Γ) (p : Q) (T : ℝ)
    (N φ : ℝ → Plane → ℝ) : Prop where
  flux : ∀ t ∈ Icc 0 T, EqOn (normal dom (d.a p t)) (N t) (frontier Ω)
  scalar : ∀ t ∈ Icc 0 T, EqOn (d.g p t) (φ t) (frontier Ω)

theorem Realizes.flow (h : d.Realizes dom p T N φ) (ht : t ∈ Icc 0 T) :
    IsPotential dom (N t) ((d.fields dom p).U t) :=
  isPotential dom (d.smooth p t) (h.flux t ht)

theorem Realizes.recover (h : d.Realizes dom p T N φ) (r : Solution dom ν T F N φ z₀ z W u) :
    EqOn u ((d.fields dom p).velocity dom z) (Icc 0 T) :=
  fun t ht => (h.flow ht).recover (r.normal t ht) (r.curl t ht)

theorem Realizes.lift (h : d.Realizes dom p T N φ) (r : Solution dom ν T F N φ z₀ z W u) :
    (d.fields dom p).Solves dom ν T F z₀ z W := by
  obtain ⟨B,hB,hb,he⟩ := r.transport
  refine ⟨r.initial,r.continuous,r.dissipation,?_,B,?_,hb,he⟩
  · filter_upwards [r.trace,ae_restrict_mem measurableSet_Icc] with t hh ht
    exact (trace_iff dom (d.trace p t) (h.scalar t ht) _ _).mp hh
  · filter_upwards [hB,ae_restrict_mem measurableSet_Icc] with t hh ht
    rwa [← h.recover r ht]

theorem Realizes.solution (h : d.Realizes dom p T N φ)
    (r : (d.fields dom p).Solves dom ν T F z₀ z W) :
    Solution dom ν T F N φ z₀ z W ((d.fields dom p).velocity dom z) := by
  refine ⟨r.initial,r.continuous,r.velocity_continuous ((d.family dom T).valid p),
    r.dissipation,fun t ht => ((h.flow ht).reconstruction (z t)).2.1,
    fun t ht => ((h.flow ht).reconstruction (z t)).1,?_,r.transport⟩
  filter_upwards [r.trace,ae_restrict_mem measurableSet_Icc] with t hh ht
  exact (trace_iff dom (d.trace p t) (h.scalar t ht) _ _).mpr hh

theorem Realizes.exists_solution (h : d.Realizes dom p T N φ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (z₀ : Scalar Ω) :
    ∃ z W u, Solution dom ν T F N φ z₀ z W u := by
  obtain ⟨z,W,r⟩ := ((d.family dom T).valid p).exists_solution hν hT hf z₀
  exact ⟨z,W,_,h.solution r⟩

theorem Realizes.unique (h : d.Realizes dom p T N φ) (hν : 0 < ν) (hT : 0 ≤ T)
    (r : Solution dom ν T F N φ z₀ z W u) (s : Solution dom ν T F N φ z₀ y V v) :
    EqOn z y (Icc 0 T) ∧ W =ᵐ[τ] V ∧ EqOn u v (Icc 0 T) := by
  obtain ⟨he,hd⟩ := (h.lift r).unique (h.lift s) ((d.family dom T).valid p) hν hT
  refine ⟨he,hd,fun t ht => ?_⟩
  rw [h.recover r ht,h.recover s ht,Fields.velocity,Fields.velocity,he ht]

end Data

end Planar.WallData
