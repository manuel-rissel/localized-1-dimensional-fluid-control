module

public import Planar.WallData.Joint

/-! # Smooth periodic wall primitives and their extension -/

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {u v : P → Plane → E} {a b : P → Plane → ℝ} {k : Plane → ℝ}
variable {f : P → ℝ → ℝ}

variable {B : (ℝ → ℝ) → Plane → ℝ}

theorem Formula.joint (hB : Formula B) (h : ∀ p, ContDiff ℝ ∞ (f p))
    (h₀ : Continuous (fun z : P × ℝ => f z.1 z.2))
    (h₁ : Continuous (fun z : P × ℝ => deriv (f z.1) z.2)) :
    Joint (fun p => B (f p)) := by
  induction hB with
  | eval hk => exact .pull h h₀ h₁ hk
  | plus _ _ ih ig => exact ih.add ig
  | times ha _ ih => exact (Joint.constant ha).smul ih

theorem Formula.twice (hB : Formula B) (h : ∀ p, ContDiff ℝ ∞ (f p))
    (h₀ : Continuous (fun z : P × ℝ => f z.1 z.2))
    (h₁ : Continuous (fun z : P × ℝ => deriv (f z.1) z.2))
    (h₂ : Continuous (fun z : P × ℝ => deriv (deriv (f z.1)) z.2)) :
    Twice (fun p => B (f p)) := by
  induction hB with
  | @eval k hk =>
    refine ⟨Joint.pull h h₀ h₁ hk,?_⟩
    simp_rw [scalar_chain (h _) hk]
    exact (Joint.pull (fun p => (contDiff_infty_iff_deriv.mp (h p)).2) h₁ h₂ hk).smul
      (Joint.constant (hk.fderiv_right (by simp)))
  | plus _ _ ih ig => exact ih.add ig
  | times ha _ ih => exact (Twice.constant ha).mul ih

theorem Formula.continuous (hB : Formula B)
    (h₀ : Continuous (fun z : P × ℝ => f z.1 z.2)) :
    Continuous (fun z : P × Plane => B (f z.1) z.2) := by
  induction hB with
  | eval hk => exact h₀.comp (continuous_fst.prodMk (hk.continuous.comp continuous_snd))
  | plus _ _ ih ig => exact ih.add ig
  | times ha _ ih => exact (ha.continuous.comp continuous_snd).mul ih

theorem Formula.dtime (hB : Formula B) {g : ℝ → ℝ → ℝ} {g' : ℝ → ℝ}
    (hd : ∀ s, HasDerivAt (fun r => g r s) (g' s) t) (x : Plane) :
    HasDerivAt (fun r => B (g r) x) (B g' x) t := by
  induction hB with
  | eval _ => exact hd _
  | plus _ _ ih ig => exact ih.add ig
  | times _ _ ih => exact ih.const_mul _

/-- The additive constant is fixed at the basepoint of the circuit. -/
def integrate (u : ℝ → ℝ) (s : ℝ) : ℝ := -(∫ r in (0:ℝ)..s, u r)

theorem integrate_deriv {u : ℝ → ℝ} (hu : Continuous u) (s : ℝ) :
    HasDerivAt (integrate u) (-u s) s :=
  (intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 s)
    hu.stronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt).neg

theorem integrate_smooth {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (integrate u) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun s => (integrate_deriv hu.continuous s).differentiableAt,?_⟩
  rw [show deriv (integrate u) = -u from funext fun s => (integrate_deriv hu.continuous s).deriv]
  exact hu.neg

theorem integrate_periodic {u : ℝ → ℝ} {L : ℝ} (hu : Continuous u)
    (h : Function.Periodic u L) (h₀ : (∫ r in (0:ℝ)..L, u r) = 0) :
    Function.Periodic (integrate u) L := by
  intro s
  simp only [integrate,h.intervalIntegral_add_eq_add 0 s (hu.intervalIntegrable),zero_add,h₀,add_zero]

theorem Formula.integrate_twice (hB : Formula B) (h : ∀ p, ContDiff ℝ ∞ (f p))
    (h₀ : Continuous (fun z : P × ℝ => f z.1 z.2))
    (h₁ : Continuous (fun z : P × ℝ => deriv (f z.1) z.2)) :
    Twice (fun p => B (integrate (f p))) := by
  have hd (p) : deriv (integrate (f p)) = -f p :=
    funext fun s => (integrate_deriv (h p).continuous s).deriv
  refine hB.twice (fun p => integrate_smooth (h p)) ?_ ?_ ?_
  · exact (intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := f) (a₀ := 0) (μ := volume) h₀).neg
  · simp_rw [hd]
    exact h₀.neg
  · simp_rw [hd,deriv.neg]
    exact h₁.neg

end Planar.WallData
