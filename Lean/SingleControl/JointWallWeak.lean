module
public import SingleControl.JointWallTraces

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Joint continuity in the energy norm for a prescribed drift and trace -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


open Planar.WallData (read read_ae)
variable {G : ℝ → H Ω} {z' : ℝ → Scalar Ω} {g : Signals c d}


variable {A : K → ℝ → ℝ} {f : Drive Ω d} {M C : ℝ} {l : VelocityInterpolation Ω C}


theorem continuous_difference {E : Type} [NormedAddCommGroup E] {S : K → E}
    (h : Continuous S) (p : K) : Continuous (fun k => ‖S k-S p‖) :=
  (h.sub continuous_const).norm

theorem weak_continuous (dom : Domain Ω Γ) (hY : ProfileLift m Y) [CompactSpace K]
    (hA : Continuous (fun i : K × ℝ => A i.1 i.2))
    (X : C(K,Solenoidal Ω)) (f : C(K,Drive Ω d)) (G : C(K,Signals c d))
    {v : K → V Ω d} {W : K → ℝ → H Ω}
    (h : ∀ k, Solution l 1 (X k).val (fun t => A k t • Y)
      (f k) (wallSignal dom c d (G k)) (v k) (W k))
    (ht : t ∈ Icc 0 d) : Continuous (fun k => W k t) := by
  obtain ⟨B,hB,hy,D,h₀,hD⟩ := harmonic_family dom hY hA d
  let S := fun k => wallSignal dom c d (G k)
  have hs : Continuous S := (wallSignal dom c d).continuous.comp G.continuous
  apply continuous_iff_continuousAt.mpr
  intro p
  have hcS := continuous_difference hs p
  let R := max (max ‖(X p).val‖ ‖f p‖) ‖S p‖
  obtain ⟨L,_,hL⟩ := data_stability dom zero_lt_one (ht.1.trans ht.2) l B R hB
  let e := fun k => L * (‖(X k).val-(X p).val‖ + ‖f k-f p‖ + ‖S k-S p‖ + ‖D (k,p)‖)
  have hc : Continuous e := continuous_const.mul
    ((((X.continuous.subtype_val.sub continuous_const).norm.add
      (f.continuous.sub continuous_const).norm).add
      hcS).add
      (D.continuous.comp (continuous_id.prodMk continuous_const)).norm)
  have he : Tendsto e (𝓝 p) (𝓝 0) := by
    have hp : e p = 0 := by simp [e,h₀]
    rw [← hp]
    exact hc.tendsto p
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => dist_nonneg) (fun k => ?_)
  rw [dist_eq_norm]
  exact (le_add_of_nonneg_right (norm_nonneg (v k-v p))).trans
    (hL (h k) (h p) (hy k) (hy p) (hD k p)
      ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _) t ht)

end SingleControl.JointWall
