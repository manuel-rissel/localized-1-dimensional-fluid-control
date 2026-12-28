module

public import SingleControl.CollarExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The two-cut expansion at the rescaled physical wavelengths
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 1100000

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

theorem rescaled_drift (dom : Domain Ω Γ) (m : Cut.OutwardLift p Y) (w : Wall L U)
    (band : Band f Ω E δ R) (W G : List (Leg U)) (α : ℝ) (b : ↥F → ℝ)
    (T : ℝ) (hx : x ∈ Ω) (hg : 0 < gain)
    (hh : ∀ n, 0 < hs₀ n) (ht : Tendsto hs₀ atTop (𝓝 0)) :
    Tendsto (fun n => (hs₀ n)⁻¹ • (delivery dom m
      (W.map (w.program band dom (gain*hs₀ n))) (G.map (w.program band dom (gain*hs₀ n)))
      α b T (gain*hs₀ n) x - x)) atTop (𝓝 (drift dom m α b T gain x)) := by
  have h₁ : Tendsto (fun n => gain*hs₀ n) atTop (𝓝[>] 0) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.const_mul gain,
      Eventually.of_forall fun n => mul_pos hg (hh n)⟩
  have h₂ := drift_limit dom m w band W G α b T hx
  have h₃ := (show Tendsto _ _ _ from h₂).comp h₁
  have h₄ := h₃.const_smul gain
  rw [show gain • drift dom m α b T 1 x = drift dom m α b T gain x by rw [drift,one_smul];rfl] at h₄
  apply h₄.congr
  intro n
  simp only [Function.comp_apply,smul_smul,mul_inv,mul_inv_cancel_left₀ hg.ne']

variable {c : Arcs (interior A') Γ} {p : Densities c} {dom : Domain (interior A') Γ}
  {Y : H (interior A')} {m : Cut.OutwardLift p Y} {B : Inlet.Band p t}
  {C₀ : Inlet.Fibre p t → Prop}

theorem applied_expansion (tube : Tube f A' E δ) (band : Band f (interior A') E δ R)
    {W G : List (Leg U)} (hg : 0 < gain)
    (hh : ∀ n, 0 < hs₀ n) (ht : Tendsto hs₀ atTop (𝓝 0))
    (d : ∀ n, Applied dom p Y f θ B K C₀ m
      (W.map (w.program band dom (gain*hs₀ n))) (G.map (w.program band dom (gain*hs₀ n)))
      α b₀ τ T (gain*hs₀ n) H₁ N) :
    Calibration.Expansion A' hs₀
      (fun n => survivors dom m
        (W.map (w.program band dom (gain*hs₀ n))) (G.map (w.program band dom (gain*hs₀ n)))
        α b₀ T (gain*hs₀ n))
      (fun n => delivery dom m
        (W.map (w.program band dom (gain*hs₀ n))) (G.map (w.program band dom (gain*hs₀ n)))
        α b₀ T (gain*hs₀ n))
      (drift dom m α b₀ T gain) := by
  refine expansion_of_displacement (C := H₁*gain) (D₀ := fun n => (d n).v.active)
    tube hh ht ?_ ?_ ?_ (drift_smooth dom m α b₀ T gain).continuous
    (fun x hx => rescaled_drift dom m w band W G α b₀ T hx hg hh ht)
  · intro n
    rw [mul_assoc]
    exact (d n).executes.step
  · intro n
    have he := (d n).executes.moves.stays
    rw [band.regular] at he
    exact he
  intro n
  rw [mul_assoc]
  exact (d n).thin

end SingleControl.CollarWave
