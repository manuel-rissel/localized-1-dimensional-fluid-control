module

public import SingleControl.CollarApplied
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The spatial multiplier of the old-fluid drift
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

theorem continuous_multiplier (dom : Domain Ω Γ) (hV : Continuous V) :
    ∃ M : Scalar Ω →L[ℝ] H Ω, ∀ z, ⇑(M z) =ᵐ[volume.restrict Ω] fun x =>
      z x • vector (V x) := by
  have hc : Continuous (fun x => vector (V x)) := vectorEquiv.continuous.comp hV
  have h : MemLp (fun x => vector (V x)) 2 (volume.restrict Ω) :=
    hc.continuousOn.memLp_of_subset_isCompact dom.bounded.isCompact_closure
      dom.isOpen.measurableSet subset_closure
  obtain ⟨C,hC⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨M,hM⟩ := bounded_multiplier (u := h.toLp _) (by
    refine ⟨C,?_⟩
    filter_upwards [h.coeFn_toLp,ae_restrict_mem dom.isOpen.measurableSet] with x hx hi
    rw [hx]
    exact hC x (subset_closure hi))
  refine ⟨M,fun z => ?_⟩
  filter_upwards [hM z,h.coeFn_toLp] with x hx hz
  rw [hx,hz]

theorem drift_multiplier (dom : Domain Ω Γ) (m : Cut.OutwardLift p Y) (α : ℝ)
    (b : ↥F → ℝ) (gain : ℝ) :
    ∃ C ≥ 0, ∀ T ≥ 0, ∃ M : Scalar Ω →L[ℝ] H Ω, ‖M‖ ≤ C*T ∧
      ∀ z, ⇑(M z) =ᵐ[volume.restrict Ω] fun x => z x • vector (drift dom m α b T gain x) := by
  obtain ⟨N,hN⟩ := continuous_multiplier dom (drift_smooth dom m α b 1 gain).continuous
  refine ⟨‖N‖,norm_nonneg _,fun T ht => ⟨T • N,?_,?_⟩⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,mul_comm]
  intro z
  filter_upwards [Lp.coeFn_smul T (N z),hN z] with x hx hz
  have hf : drift dom m α b T gain x = T • drift dom m α b 1 gain x := by
    rw [drift,drift,one_smul,smul_comm]
  rw [smul_apply,hx,Pi.smul_apply,hz,hf,
    show vector (T • drift dom m α b 1 gain x) = T • vector (drift dom m α b 1 gain x)
      from map_smul vectorEquiv T _,smul_comm]

end SingleControl.CollarWave
