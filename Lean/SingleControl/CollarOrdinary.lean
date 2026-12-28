module

public import SingleControl.CollarFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# First-order expansion of each ordinary flow from moving initial points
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

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {q : Window B U u} {e : Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}

variable {H₀ : Set ℝ} {V₀ : ℝ}

variable {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)} {J : Plane → Prop}

variable {r₀ : ℝ} {o : Signed.OutsideData m q e a r₀}

variable {ξ H₁ : ℝ}

variable {ι : Type} {A₀ : ι → ℝ → ℝ} {μ₀ : ℝ → ℝ} {C₀ : Inlet.Fibre p t → Prop}


variable {ψ φ : ℝ → ℝ}

variable {b₁ : ℝ → ℝ} {p₁ : Calibration.Preparation b₁}
  {r₁ R₁ gain B₁ B₂ O : ℝ} {V : Plane → Plane}

variable {z₀ z₁ : ℝ → Plane} {v₀ v₁ : Plane}

def FirstOrder (x v : Plane) (z : ℝ → Plane) :=
  Tendsto (fun h => h⁻¹ • (z h-x)) (𝓝[>] (0:ℝ)) (𝓝 v)

namespace FirstOrder

theorem const (x : Plane) : FirstOrder x 0 (fun _ => x) := by
  simp [FirstOrder]

theorem tendsto (hz : FirstOrder x v₀ z₀) :
    Tendsto z₀ (𝓝[>] (0:ℝ)) (𝓝 x) := by
  have hi : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have he := (hi.smul (show Tendsto _ _ _ from hz)).add_const x
  rw [zero_smul,zero_add] at he
  apply he.congr'
  filter_upwards [eventually_small] with h hh
  exact (show h • h⁻¹ • (z₀ h - x) + x = z₀ h by rw [smul_inv_smul₀ hh.1.ne',sub_add_cancel])

theorem shift (hz : FirstOrder x v₀ z₀)
    (hp : Tendsto (fun h => h⁻¹ • (z₁ h-z₀ h)) (𝓝[>] 0) (𝓝 v₁)) :
    FirstOrder x (v₀+v₁) z₁ := by
  apply ((show Tendsto _ _ _ from hz).add hp).congr
  intro h
  rw [← smul_add,add_comm,sub_add_sub_cancel]

theorem ordinary (hz : FirstOrder x v₀ z₀) (g : Switched.Generator X A)
    (hX : Continuous X) (r : ℝ) :
    FirstOrder x (v₀ + r • X x) (fun h => g.Φ (r*h) (z₀ h)) := by
  apply hz.shift
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp ((hX.const_smul r).continuousAt
    (x := x)) (ε/2) (half_pos he)
  filter_upwards [eventually_small,below_eventually (|r| * A) (half_pos hδ),
    (Metric.tendsto_nhds.mp hz.tendsto) _ (half_pos hδ)] with h hh ht hy
  let u := shortPath g r h (z₀ h)
  let F := fun s => h⁻¹ • u s - s • r • X x
  let D := fun s => r • X (u s) - r • X x
  have hdF (s : ℝ) : HasDerivAt F (D s) s := by
    apply (((short_deriv g r h (z₀ h) s).const_smul h⁻¹).sub
      ((hasDerivAt_id' s).smul_const (r • X x))).congr_deriv
    rw [smul_smul,show h⁻¹*(r*h) = r by have := hh.1;field_simp,one_smul]
  have hD (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : ‖D s‖ ≤ ε/2 := by
    have hle : dist (u s) (z₀ h) ≤ |r| * A*h := short_dist g r hh.1 _ (Ico_subset_Icc_self hs)
    have hs₀ : dist (u s) x < δ :=
      (dist_triangle _ (z₀ h) x).trans_lt ((add_lt_add (hle.trans_lt ht) hy).trans_eq
        (add_halves δ))
    rw [show ‖D s‖ = dist (r • X (u s)) (r • X x) from (dist_eq_norm _ _).symm]
    exact (hd hs₀).le
  have hF := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
    (f' := D) (fun s _ => (hdF s).hasDerivWithinAt) hD 1 (right_mem_Icc.mpr zero_le_one)
  simp only [F,u,short_start,short_end,one_smul,zero_smul,sub_zero,mul_one] at hF
  rw [dist_eq_norm,smul_sub,sub_right_comm]
  exact hF.trans_lt (half_lt_self he)

end FirstOrder
end SingleControl.CollarWave
