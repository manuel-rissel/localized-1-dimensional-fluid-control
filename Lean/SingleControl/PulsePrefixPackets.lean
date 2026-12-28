module

public import SingleControl.PulseCutLimit
public import SingleControl.PulseTestStream
import Mathlib.Tactic.Positivity

/-!
# Cumulative velocity pairing of physical packets

The tested impulse approaches the wall input integrated up to any
prescribed time, including observation within a pulse slot.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {L δ x y : ℝ} {m : ℕ} {A E Γ : Set Plane} {f : Frame L} {Y : Plane → Plane}
  {φ : Fin m → ℝ → ℝ} {ξ : Plane → ℝ} {d : ListData m}
  {κ : Type*} {l : Filter κ} {N : κ → ℕ} {h : κ → ℝ}

def tracePrefix (f : Frame L) (Y : Plane → Plane) (d : ListData m)
    (φ : Fin m → ℝ → ℝ) (ξ : Plane → ℝ) (x y τ : ℝ) :=
  ∫ t in Ioc x y ∩ Iic τ, ∑ j, d.rate j t * response f Y d φ ξ j

theorem Tube.prefix_packets (T : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) (hper : ∀ j, Function.Periodic (φ j) L)
    (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) (hwξ : ∀ x ∈ frontier A, ξ x = 0)
    (hs : Solvable f A Y d φ δ) (hg : ∀ j, Continuous (d.rate j))
    (h₀ : ∀ n, 0 < h n) (hn : ∀ n, x + N n * h n = y) (ht : Tendsto h l (𝓝 0))
    (u : ∀ n, Fin (N n) × Fin m → Flow)
    (hu : ∀ᶠ n in l, ∀ a, ForSlot f A Y (φ a.2) (d.slots x (h n) (h₀ n) a) (u n a))
    (V : ∀ n, Fin (N n) × Fin m → Scalar (interior A))
    (hV : ∀ᶠ n in l, ∀ a, ⇑(V n a) =ᵐ[volume.restrict (interior A)]
      u n a (ListData.ending x (h n) a)) (τ : ℝ) :
    Tendsto (fun n => ∑ a : Fin (N n) × Fin m,
      if ListData.ending x (h n) a ≤ τ then
        ⟪recover dom (V n a),recover dom (T.laplaceTest (hξ.of_le (by simp)))⟫_ℝ else 0) l
      (𝓝 (tracePrefix f Y d φ ξ x y τ)) := by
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
  refine (d.cut_limit _ _ hp hg h₀ hn ht τ).congr' ?_
  filter_upwards [hu,hV,ht.eventually (gt_mem_nhds zero_lt_one),
    hh.eventually (gt_mem_nhds T.depth)] with n hslot hval h₁ hδ
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let a := (i,j)
  have hr' : (d.slots x (h n) (h₀ n) a).r ∈ Ioo 0 δ :=
    ⟨(d.slots x (h n) (h₀ n) a).pos,
      ((d.radius_bounds x (h₀ n) h₁.le a).2).trans_lt hδ⟩
  obtain ⟨hp',hb'⟩ := hw j _ hr'
  rw [T.packet_sign dom _ hwξ (hval (i,j))]
  exact congrArg (fun s => if ListData.ending x (h n) a ≤ τ then -s else 0)
    (T.end_eq (hslot a).1 hp' (hslot a).2 hb' ξ).symm

end SingleControl.Pulse.Cartesian
