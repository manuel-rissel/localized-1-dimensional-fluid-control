module

public import SingleControl.CollarOrdinary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Fast waves have zero first-order displacement at every interior point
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

namespace FirstOrder

theorem compact_step (A : Action w f Ω) (hh : 0 < h) (hM : 0 ≤ M)
    (hy : M*h^2 + dist y x < r)
    (hv : ∀ z ∈ Metric.closedBall x r, ‖A.flow.Z z‖ ≤ M*h^2) :
    dist (A.flow.Φ 1 y) y ≤ M*h^2 := by
  let S := A.path 1 y ⁻¹' Metric.ball x r
  have he (s) (hs : s ∈ Icc (0:ℝ) 1) (hs' : Ico 0 s ⊆ S) :=
    A.travel (x := y) (r := 1) (by simp) hs (pow_pos hh 2) hM
      (fun _ hu => hv _ (Metric.ball_subset_closedBall (hs' hu)))
  have hi : Icc 0 1 ⊆ S := continue_open
    (Metric.isOpen_ball.preimage (A.continuous 1 y)) (fun s hs hs' =>
      Metric.mem_ball.mpr ((dist_triangle _ y x).trans_lt
        ((add_le_add_left (he s hs hs') _).trans_lt hy)))
  simpa only [Action.path,one_mul] using he 1 (right_mem_Icc.mpr zero_le_one)
    (Ico_subset_Icc_self.trans hi)

theorem fast (hz : FirstOrder x v₀ z₀) (w : Wall L U) (l : Leg U)
    (band : Band f Ω E δ R) (dom : Domain Ω Γ) (hx : x ∈ Ω) :
    FirstOrder x v₀ (fun h => (w.program band dom h l).flow.Φ 1 (z₀ h)) := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (dom.isOpen.mem_nhds hx)
  have hs' := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hs
  obtain ⟨M,hM,hm⟩ := w.compact_speed band dom l (isCompact_closedBall _ _) hs'
  have hi : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun h => M*h^2 + dist (z₀ h) x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((hi.pow 2).const_mul M).add (hz.tendsto.dist
      (tendsto_const_nhds (x := x)))
  have he : Tendsto (fun h => h⁻¹ • ((w.program band dom h l).flow.Φ 1 (z₀ h) - z₀ h))
      (𝓝[>] 0) (𝓝 (0:Plane)) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [eventually_small,hm,ht.eventually (gt_mem_nhds (half_pos hr)),
      below_eventually M he] with h hh hv hy he'
    have hd := compact_step (w.program band dom h l) hh.1 hM hy hv
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh.1),← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hh.1.le)).trans_lt
      ((show h⁻¹ * (M*h^2) = M*h by have := hh.1;field_simp).trans_lt he')
  simpa only [add_zero] using hz.shift he

theorem waves (hz : FirstOrder x v₀ z₀) (w : Wall L U) (W : List (Leg U))
    (band : Band f Ω E δ R) (dom : Domain Ω Γ) (hx : x ∈ Ω) :
    FirstOrder x v₀ (fun h => Signed.forward_waves (W.map (w.program band dom h)) (z₀ h)) := by
  induction W generalizing z₀ with
  | nil => exact hz
  | cons l W ih => exact ih (hz.fast w l band dom hx)

end FirstOrder
end SingleControl.CollarWave
