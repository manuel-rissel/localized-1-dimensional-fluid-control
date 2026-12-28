module
public import SingleControl.MeshEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Traces on successive intervals with signed pulses -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d s e w η ε : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

open SingleControl.Pulse.Cartesian hiding recover
open scoped InnerProductSpace
variable {R : ℝ} {l : VelocityInterpolation Ω R}
  {M : ℝ → Scalar Ω →L[ℝ] H Ω} {P : V Ω T →L[ℝ] Load Ω T}
  {u v : ℝ → X Ω} {U W : ℝ → H Ω} {D₀ : Load Ω T} {y : H Ω}

open SingleControl.Pulse.Cartesian.SlotEnergy
variable {r : Fin n → Scalar Ω} {i : Fin n}
  {σ : Fin n → Pulse.Slot} {γ h Δ : ℝ} {D₁ : Fin n → ℝ → Scalar Ω}
variable {A₀ A₁ : ℝ → ℝ} {ζ₀ ζ₁ : Plane → ℝ}
variable {g₀ : Signals c T} {q₀ q₁ : Cone.Rough.BoundaryData c}
  {b₁ : Fin n → ℝ → ℝ} {L₁ : Fin n → ℝ → H Ω}

def InSlots (σ : Fin n → Pulse.Slot) (b₁ : Fin n → ℝ → ℝ) :=
  ∀ j, Function.support (b₁ j) ⊆ (σ j).window

def total (b₁ : Fin n → ℝ → ℝ) (t : ℝ) := ∑ j, b₁ j t

theorem Prior.sum_eq (hp : Prior σ i s d) (hb : InSlots σ b₁)
    {t : ℝ} (ht : t ∈ Icc s (σ i).stop) :
    total b₁ t = b₁ i t := by
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
  intro j _ hj
  by_contra hn
  have h' := hb j hn
  rcases lt_or_gt_of_ne hj with h|h
  · exact h'.2.not_ge ((hp.before j h).trans ht.1)
  exact h'.1.not_ge (ht.2.trans (hp.after j h))

theorem local_trace (hs : ∀ i, (σ i).stop ≤ T)
    (hb : InSlots σ b₁)
    (hg : ∀ᵐ t ∂time T, g t = A₀ t • q₀ + total b₁ t • q₁)
    (h₀ : ⇑q₀ =ᵐ[Cone.Inlet.ds c] ζ₀ ∘ c.ξ) (h₁ : ⇑q₁ =ᵐ[Cone.Inlet.ds c] ζ₁ ∘ c.ξ)
    (i : Fin n) : OnPair c g σ i d ζ₀ ζ₁ A₀ (b₁ i) := by
  intro s hp
  have hi : Icc s (σ i).stop ⊆ Icc 0 T :=
    Icc_subset_Icc hp.nonneg (hs i)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hi hg,ae_restrict_mem measurableSet_Icc]
    with t ht ht'
  rw [ht,hp.sum_eq hb ht']
  filter_upwards [Lp.coeFn_add (A₀ t • q₀) (b₁ i t • q₁),Lp.coeFn_smul (A₀ t) q₀,
    Lp.coeFn_smul (b₁ i t) q₁,h₀,h₁] with y h' h'' h''' h₀' h₁'
  simp only [h',Pi.add_apply,h'',h''',Pi.smul_apply,h₀',h₁',Function.comp_apply,smul_eq_mul]

end SingleControl.Mesh
