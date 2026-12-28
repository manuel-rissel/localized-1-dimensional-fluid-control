module

public import SingleControl.CollarTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Spatial adjoint expansion on the moving survivor sets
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
local notation "dm" => volume.restrict (interior A')

theorem expansion_of_displacement (tube : Tube f A' E δ)
    (hh : ∀ n, 0 < hs₀ n) (ht : Tendsto hs₀ atTop (𝓝 0))
    (hm : ∀ n, Motion.Step (interior A') (S₀ n) (D₀ n) (F₀ n) (C*hs₀ n))
    (hg : ∀ n, MapsTo (F₀ n) (S₀ n) (interior A'))
    (hs : ∀ n, Motion.Thin (interior A') (S₀ n) (C*hs₀ n))
    (hV : Continuous V)
    (hv : ∀ x ∈ interior A', Tendsto (fun n => (hs₀ n)⁻¹ • (F₀ n x-x)) atTop (𝓝 (V x))) :
    Calibration.Expansion A' hs₀ S₀ F₀ V := by
  intro ξ hξ hz
  obtain ⟨G,hG⟩ := shift_bound tube hξ hz C
  have hq : MemLp ξ 2 dm := hξ.continuous.continuousOn.memLp_of_subset_isCompact
    tube.compact isOpen_interior.measurableSet interior_subset
  let d := fun x => fderiv ℝ ξ x (V x)
  let g := fun n => (hs₀ n)⁻¹ • Motion.testShift (S₀ n) (F₀ n) ξ
  have hr (n : ℕ) : MemLp (g n) 2 dm := ((hm n).test_mem hq).const_smul _
  have hd : MemLp d 2 dm :=
    ((hξ.continuous_fderiv (by simp)).clm_apply hV).continuousOn.memLp_of_subset_isCompact
      tube.compact isOpen_interior.measurableSet interior_subset
  refine ⟨hd.toLp _,fun n => (hr n).toLp _,hd.coeFn_toLp,?_,?_⟩
  · exact dominated_scalar tube.compact hr hd
      (fun n => hG _ (hh n) (hm n) (hg n) (hs n))
      (fun x hx => shift_convergence tube hξ hx hh ht hs (hv _ hx))
  refine Eventually.of_forall fun n => ?_
  filter_upwards [(hr n).coeFn_toLp] with x hx
  rw [hx]
  exact (mul_inv_cancel_left₀ (hh n).ne' _).symm

end SingleControl.CollarWave
