module
public import SingleControl.InjectDepend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Continuity of the auxiliary wall endpoint on a parameter space -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {dom : Domain Ω Γ} {a b e : ℝ → ℝ}
  {u v : Scalar Ω} {V Dg : H Ω} {L : Lift Ω ψ} {Y : ℝ → H Ω} {δ : ℝ}


variable {I : Type*} [TopologicalSpace I] {α : I → ℝ → ℝ}

theorem Vorticity.end_unique (h : Vorticity dom S x F (fun t v => a t*ψ v) w Y)
    (h' : Vorticity dom S x F (fun t v => a t*ψ v) z G)
    (hψ : ContDiff ℝ ∞ ψ) (ha : ContinuousOn a (Icc 0 S)) (hS : 0 < S)
    (hf : MemLp F 2 τ) : z S = w S := by
  obtain ⟨C,_,hc⟩ := h.difference hψ ha hS hf
  have hm : Amplitude S (a-a) (deriv (a-a)) := by
    rw [sub_self]
    exact ⟨rfl,fun t _ => by simp,by simp; exact continuous_zero.continuousOn⟩
  have hz := hc h' hf hm rfl (δ := 0) (by simp) zero_le_one
  simp [work] at hz
  exact sub_eq_zero.mp hz

theorem amplitude_distance (S : ℝ) (hs : ∀ i, ContDiff ℝ ∞ (α i))
    (ht : ∀ k, Continuous fun p : I × ℝ => iteratedDeriv k (α p.1) p.2) :
    ∃ d : I → I → ℝ, (∀ i, Continuous fun j => d j i) ∧ (∀ i, d i i = 0) ∧
      ∀ j i, ∀ t ∈ Icc 0 S, |(α j-α i) t| ≤ d j i ∧ |deriv (α j-α i) t| ≤ d j i := by
  have h₀ : Continuous fun p : I × ℝ => α p.1 p.2 := by simpa using ht 0
  have h₁ : Continuous fun p : I × ℝ => deriv (α p.1) p.2 := by simpa using ht 1
  let f : C(I × Icc (0:ℝ) S,ℝ × ℝ) :=
    ⟨fun p => (α p.1 p.2,deriv (α p.1) p.2),
      (h₀.prodMk h₁).comp (continuous_fst.prodMk continuous_snd.subtype_val)⟩
  refine ⟨fun j i => ‖f.curry j - f.curry i‖,fun _ =>
    (f.curry.continuous.sub continuous_const).norm,fun _ => by simp,?_⟩
  intro j i t ht'
  have hm := (f.curry j - f.curry i).norm_coe_le_norm ⟨t,ht'⟩
  rw [deriv_sub ((hs j).differentiable (by simp) t) ((hs i).differentiable (by simp) t)]
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hm
  exact max_le_iff.mp hm

end SingleControl.Injection
