module

public import SingleControl.CollarDifferential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# First-order expansion of a short physical translation through either side of the wall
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

open Metric

def shortPath (g : Switched.Generator X A) (r h : ℝ) (x : Plane) (s : ℝ) :=
  g.Φ (r*h*s) x

theorem short_deriv (g : Switched.Generator X A) (r h : ℝ) (x : Plane) (s : ℝ) :
    HasDerivAt (shortPath g r h x) ((r*h) • X (shortPath g r h x s)) s := by
  exact ((g.curve x (r*h*s)).scomp s ((hasDerivAt_id' s).const_mul (r*h))).congr_deriv
    (by rw [mul_one]; rfl)

theorem short_start (g : Switched.Generator X A) (r h : ℝ) (x : Plane) :
    shortPath g r h x 0 = x := by rw [shortPath,mul_zero,g.identity]

theorem short_end (g : Switched.Generator X A) (r h : ℝ) (x : Plane) :
    shortPath g r h x 1 = g.Φ (r*h) x := by rw [shortPath,mul_one]

theorem short_dist (g : Switched.Generator X A) (r : ℝ)
    (hh : 0 < h) (x : Plane) (hs : s ∈ Icc (0:ℝ) 1) :
    dist (shortPath g r h x s) x ≤ |r| * A*h := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (g.bounded x)
  have hp := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s)
    (f' := fun v => (r*h) • X (shortPath g r h x v)) (C := |r| * A*h)
    (fun v _ => (short_deriv g r h x v).hasDerivWithinAt) (fun v _ => by
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hh,mul_right_comm |r| A]
      exact mul_le_mul_of_nonneg_left (g.bounded _) (by positivity)) s (right_mem_Icc.mpr hs.1)
  rw [short_start,← dist_eq_norm,sub_zero] at hp
  exact hp.trans (mul_le_of_le_one_right (by positivity) hs.2)

namespace Projection
variable (P : Projection w z f R)

theorem step_deriv (g : Switched.Generator X A) (hh : 0 < h) (r : ℝ) (x : Plane)
    (v : Plane) (s : ℝ) :
    HasDerivAt (fun q => P.scaled h (shortPath g r h x q) - q • v)
      (r • P.push X (shortPath g r h x s) - v) s := by
  have he := ((P.smP.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    (short_deriv g r h x s)).const_smul h⁻¹
  apply (he.sub ((hasDerivAt_id' s).smul_const v)).congr_deriv
  rw [map_smul,smul_smul,show h⁻¹*(r*h) = r by field_simp,one_smul]
  rfl

theorem step (g : Switched.Generator X A) (hh : 0 < h) (he : 0 < ε)
    (hs : s ∈ Icc (0:ℝ) 1) {v : Plane}
    (hp : ∀ q ∈ Icc (0:ℝ) 1, dist (r • P.push X (shortPath g r h x q)) v ≤ ε) :
    dist (P.scaled h (shortPath g r h x s)) (P.scaled h x + s • v) ≤ ε := by
  have hc := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s)
    (f' := fun q => r • P.push X (shortPath g r h x q) - v) (C := ε)
    (fun q _ => (P.step_deriv g hh r x v q).hasDerivWithinAt)
    (fun q hq => by rw [← dist_eq_norm]; exact hp q ⟨hq.1,hq.2.le.trans hs.2⟩)
    s (right_mem_Icc.mpr hs.1)
  rw [short_start,zero_smul,sub_zero,sub_zero,sub_sub,add_comm (s • v),← dist_eq_norm] at hc
  exact hc.trans (mul_le_of_le_one_right he.le hs.2)

theorem expansion (b : Band f Ω E δ R) (g : Switched.Generator X A)
    (hX : ContDiff ℝ ∞ X) (r : ℝ) (he : 0 < ε) :
    ∃ ρ > 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ x₀ ∈ closure Ω, ∀ x, dist x x₀ ≤ ρ → ∀ s ∈ Icc (0:ℝ) 1,
        dist (P.scaled h (shortPath g r h x s))
          (P.scaled h x + s • r • P.push X x₀) ≤ ε := by
  obtain ⟨N,hN⟩ := b.tube.compact.isBounded.subset_closedBall (0:Plane)
  have hc := (P.push_smooth hX).continuous.const_smul r
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:Plane) (N+1)).uniformContinuousOn_of_continuous hc.continuousOn) ε he
  let ρ := min δ 1 / 4
  have hp : 0 < ρ := by unfold ρ; positivity
  have ht : Tendsto (fun h => |r| * A*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul (|r| * A)
  refine ⟨ρ,hp,?_⟩
  filter_upwards [eventually_small,ht.eventually (gt_mem_nhds hp)] with h hh hl
  intro x₀ hx₀ x hx s hs
  apply P.step g hh.1 he hs
  intro q hq
  have hm := (dist_triangle _ _ x₀).trans (add_le_add (short_dist g r hh.1 x hq) hx)
  have hn : dist x₀ 0 ≤ N := mem_closedBall.mp (hN hx₀)
  apply le_of_lt
  apply hd (x := shortPath g r h x q) (y := x₀)
  · apply mem_closedBall.mpr
    refine (dist_triangle _ x₀ _).trans ?_
    linarith [show ρ ≤ 1 / 4 by unfold ρ; gcongr; exact min_le_right _ _]
  · exact mem_closedBall.mpr (by linarith)
  · linarith [show ρ ≤ δ / 4 by unfold ρ; gcongr; exact min_le_left _ _]

end Projection
end SingleControl.CollarWave
