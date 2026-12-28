module

public import SingleControl.CollarDominated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Dirichlet tests on survivors and on the discarded strip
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

open MeasureTheory
variable {A' S : Set Plane} {ξ₀ : Plane → ℝ} {V₀' : Plane → Plane}
  {hs₀ : ℕ → ℝ} {S₀ D₀ : ℕ → Set Plane} {F₀ : ℕ → Plane → Plane}

theorem nearest (tube : Tube f A' E δ) (hx : x ∈ interior A') :
    ∃ y ∈ frontier A', 0 < dist x y ∧ Metric.infDist x (frontier (interior A')) = dist x y := by
  rw [tube.wall_interior]
  have hn : (frontier A').Nonempty := tube.wall.symm ▸ range_nonempty _
  obtain ⟨y,hy,h⟩ := isClosed_frontier.exists_infDist_eq_dist hn x
  exact ⟨y,hy,dist_pos.mpr (fun he => hy.2 (he ▸ hx)),h⟩

theorem shift_bound (tube : Tube f A' E δ) (hξ : ContDiff ℝ ∞ ξ₀)
    (hz : ∀ x ∈ frontier A', ξ₀ x = 0) (C : ℝ) :
    ∃ G : ℝ, ∀ h > 0, ∀ {S D : Set Plane} {F : Plane → Plane},
      Motion.Step (interior A') S D F (C*h) → MapsTo F S (interior A') →
      Motion.Thin (interior A') S (C*h) →
      ∀ x ∈ interior A', ‖h⁻¹ • Motion.testShift S F ξ₀ x‖ ≤ G := by
  obtain ⟨R,hR⟩ := tube.compact.isBounded.subset_closedBall (0:Plane)
  obtain ⟨N,hN⟩ := hξ.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0:Plane) R) (isCompact_closedBall _ _)
  refine ⟨N*C,?_⟩
  intro h hh S D F hf hg ht x hx
  have he : ‖Motion.testShift S F ξ₀ x‖ ≤ N*(C*h) := by
    rw [Motion.testShift,Pi.sub_apply]
    by_cases hs : x ∈ S
    · rw [indicator_of_mem hs,Function.comp_apply,← dist_eq_norm,dist_comm]
      exact (hN.dist_le_mul x (hR (interior_subset hx)) (F x)
        (hR (interior_subset (hg hs)))).trans
          (mul_le_mul_of_nonneg_left (hf.small x hs) N.coe_nonneg)
    obtain ⟨y,hy,_,h⟩ := nearest tube hx
    have hy' : y ∈ A' := tube.compact.isClosed.closure_eq ▸ hy.1
    rw [indicator_of_notMem hs,← hz y hy,← dist_eq_norm,dist_comm]
    exact (hN.dist_le_mul _ (hR (interior_subset hx)) _ (hR hy')).trans
      (mul_le_mul_of_nonneg_left (h.symm.trans_le (ht x ⟨hx,hs⟩)) N.coe_nonneg)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)]
  exact (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hh.le)).trans_eq (by field_simp)

theorem shift_convergence (tube : Tube f A' E δ) (hξ : ContDiff ℝ ∞ ξ₀) (hx : x ∈ interior A')
    (hh : ∀ n, 0 < hs₀ n) (ht : Tendsto hs₀ atTop (𝓝 0))
    (hs : ∀ n, Motion.Thin (interior A') (S₀ n) (C*hs₀ n))
    (hv : Tendsto (fun n => (hs₀ n)⁻¹ • (F₀ n x-x)) atTop (𝓝 v₀)) :
    Tendsto (fun n => (hs₀ n)⁻¹ • Motion.testShift (S₀ n) (F₀ n) ξ₀ x) atTop
      (𝓝 (fderiv ℝ ξ₀ x v₀)) := by
  obtain ⟨y,_,hy,he⟩ := nearest tube hx
  have ht' : Tendsto (fun n => C * hs₀ n) atTop (𝓝 0) := by simpa using ht.const_mul C
  have h₁ : Tendsto (fun n => F₀ n x-x) atTop (𝓝 0) := by
    simpa only [smul_inv_smul₀ (hh _).ne',zero_smul] using ht.smul hv
  have h₂ := ((hξ.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
    (s := univ)).lim h₁ (Eventually.of_forall fun _ => mem_univ _) hv
  apply h₂.congr'
  filter_upwards [ht'.eventually (gt_mem_nhds hy)] with n hn
  have hmem : x ∈ S₀ n := by_contra fun h => hn.not_ge (he.symm.trans_le (hs n x ⟨hx,h⟩))
  rw [Motion.testShift,Pi.sub_apply,indicator_of_mem hmem,Function.comp_apply,add_sub_cancel]

end SingleControl.CollarWave
