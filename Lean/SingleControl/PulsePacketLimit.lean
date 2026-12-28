module

public import SingleControl.PulseQuadrature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The integrated packet moment in ordinary pulses

This is the limit of the signed packet contribution with the actual
time multiplier evaluated at every slot endpoint. The physical packet
family can be chosen independently on each mesh.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

variable {L δ R x y : ℝ} {m : ℕ} {A E : Set Plane} {f : Frame L} {Y : Plane → Plane}
  {φ : Fin m → ℝ → ℝ} {ξ : Plane → ℝ} {d : ListData m} {ρ : ℝ → ℝ}
  {κ : Type*} {l : Filter κ} {N : κ → ℕ} {h : κ → ℝ}

def traceIntegral (f : Frame L) (Y : Plane → Plane) (d : ListData m)
    (φ : Fin m → ℝ → ℝ) (ξ : Plane → ℝ) (ρ : ℝ → ℝ) (x y : ℝ) :=
  ∫ t in x..y, ∑ j, ρ t * d.rate j t * response f Y d φ ξ j

theorem Tube.weighted_packets (T : Tube f A E δ) (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) (hper : ∀ j, Function.Periodic (φ j) L)
    (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) (hwξ : ∀ x ∈ frontier A, ξ x = 0)
    (hs : Solvable f A Y d φ δ) (hg : ∀ j, Continuous (d.rate j)) (hr : Continuous ρ)
    (hR : 0 ≤ R) (hb : ∀ t ∈ Icc x y, |ρ t| ≤ R)
    (h₀ : ∀ n, 0 < h n) (hn : ∀ n, x + N n * h n = y) (ht : Tendsto h l (𝓝 0))
    (u : ∀ n, Fin (N n) × Fin m → Flow)
    (hu : ∀ᶠ n in l, ∀ a, ForSlot f A Y (φ a.2) (d.slots x (h n) (h₀ n) a) (u n a)) :
    Tendsto (fun n => ∑ a : Fin (N n) × Fin m, -ρ (ListData.ending x (h n) a) *
      ∫ z in interior A, u n a (ListData.ending x (h n) a) z * ξ z) l
      (𝓝 (traceIntegral f Y d φ ξ ρ x y)) := by
  obtain ⟨w,hw⟩ := hs.family
  let P := fun j r => ∫ z in interior A, w j r 0 z * ξ z
  have hp : ∀ j, Tendsto (fun r => P j r / r) (𝓝[>] 0)
      (𝓝 (-response f Y d φ ξ j)) := by
    intro j
    have hv := f.profiles hY (hφ j) (hper j) (d.valid j) (d.A j)
    have he := T.pairing (w j) (fun _ => 0) hv (contDiff_const.smul hY) hξ hwξ
      (fun r h => (hw j r h).1) (fun r h => (hw j r h).2)
    simpa only [P,response,direction,Frame.scale_flux,Pi.smul_apply,smul_eq_mul] using! he
  have hh : Tendsto (fun n => h n * (d.G+1)) l (𝓝 0) := by simpa using ht.mul_const (d.G+1)
  refine (d.weighted_limit _ _ hp hg hr hR hb h₀ hn ht).congr' ?_
  filter_upwards [hu,ht.eventually (gt_mem_nhds zero_lt_one),
    hh.eventually (gt_mem_nhds T.depth)] with n hslot h₁ hδ
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let a := (i,j)
  have hr' : (d.slots x (h n) (h₀ n) a).r ∈ Ioo 0 δ :=
    ⟨(d.slots x (h n) (h₀ n) a).pos,
      ((d.radius_bounds x (h₀ n) h₁.le a).2).trans_lt hδ⟩
  obtain ⟨hp',hb'⟩ := hw j _ hr'
  exact congrArg (fun s => -ρ (ListData.ending x (h n) a) * s)
    (T.end_eq (hslot a).1 hp' (hslot a).2 hb' ξ).symm

end SingleControl.Pulse.Cartesian
