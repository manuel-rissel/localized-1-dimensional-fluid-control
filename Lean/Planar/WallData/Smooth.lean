module

public import Planar.WallData.Stability

/-! # Specialization to smooth controls in time and arclength -/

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

variable {H₀ : ℝ → ℝ → ℝ}

theorem partial_space (h : ContDiff ℝ ∞ (Function.uncurry H₀)) :
    Continuous (fun z : ℝ × ℝ => deriv (H₀ z.1) z.2) := by
  refine ((h.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e₂))).congr ?_
  rintro ⟨t,x⟩
  exact ((h.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))).deriv.symm

theorem partial_time (h : ContDiff ℝ ∞ (Function.uncurry H₀)) :
    (∀ s, Differentiable ℝ (fun t => H₀ t s)) ∧
    Continuous (fun z : ℝ × ℝ => deriv (fun t => H₀ t z.2) z.1) := by
  have hd (t x : ℝ) : HasDerivAt (fun r => H₀ r x)
      (fderiv ℝ (Function.uncurry H₀) (t,x) e₁) t := by
    have hh := (h.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
    exact hh
  exact ⟨fun s t => (hd t s).differentiableAt,
    ((h.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e₁))).congr
      fun z => (hd z.1 z.2).deriv.symm⟩

/-- Smoothness is measured intrinsically in time and arclength. -/
def Smooth (c : Wall dom) (N : ℝ → Plane → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun z : ℝ × ℝ => N z.1 (c.path z.2))

theorem of_smooth {N φ : ℝ → Plane → ℝ} (hN : Smooth c N) (hφ : Smooth c φ)
    (hb : ∀ t ∈ Icc 0 T, c.Balanced (N t)) :
    Controls c T (fun _ : Unit => N) (fun _ => φ) := by
  have hc : Continuous (fun z : (Unit × ℝ) × ℝ => (z.1.2,z.2)) :=
    (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have h₀ : ContDiff ℝ ∞ (Function.uncurry (fun t => c.restriction (N t))) := hN
  have h₁ : ContDiff ℝ ∞ (Function.uncurry (fun t => c.restriction (φ t))) := hφ
  exact ⟨fun _ => hb,fun p => h₀.comp ((contDiff_const (c := p.2)).prodMk contDiff_id),
    fun p => h₁.comp ((contDiff_const (c := p.2)).prodMk contDiff_id),
    h₀.continuous.comp hc,h₁.continuous.comp hc,(partial_space h₀).comp hc,
    (partial_space h₁).comp hc,fun _ => (partial_time h₁).1,(partial_time h₁).2.comp hc⟩

theorem lemma_A_2_smooth {N φ : ℝ → Plane → ℝ} (hN : Smooth c N) (hφ : Smooth c φ)
    (hb : ∀ t ∈ Icc 0 T, c.Balanced (N t)) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (z₀ : Scalar Ω) :
    ∃ z W u, Solution dom ν T F N φ z₀ z W u ∧
      ∀ y V v, Solution dom ν T F N φ z₀ y V v →
        EqOn z y (Icc 0 T) ∧ W =ᵐ[τ] V ∧ EqOn u v (Icc 0 T) := by
  have h := of_smooth hN hφ hb
  obtain ⟨z,W,u,r⟩ := h.exists_solution hν hT hf () z₀
  exact ⟨z,W,u,r,fun _ _ _ s => h.unique (p := ()) hν hT.le r s⟩

end Planar.WallData
