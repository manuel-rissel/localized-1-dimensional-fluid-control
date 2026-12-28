module

public import SingleControl.CollarDrift
public import SingleControl.CalibrationShiftLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Strong convergence of uniformly bounded test functions in the fluid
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

theorem dominated_scalar (hc : IsCompact A')
    {r : ℕ → Plane → ℝ} {d : Plane → ℝ}
    (hr : ∀ n, MemLp (r n) 2 dm) (hd : MemLp d 2 dm)
    (hb : ∀ n, ∀ x ∈ interior A', ‖r n x‖ ≤ C)
    (hv : ∀ x ∈ interior A', Tendsto (fun n => r n x) atTop (𝓝 (d x))) :
    Tendsto (fun n => (hr n).toLp (r n)) atTop (𝓝 (hd.toLp d)) := by
  have : IsFiniteMeasure dm := isFiniteMeasure_restrict.mpr
    ((measure_mono interior_subset).trans_lt hc.measure_lt_top).ne
  have he : Tendsto (fun n => ∫ x, (r n x - d x)^2 ∂dm) atTop (𝓝 0) := by
    rw [show (0:ℝ) = ∫ _x, (0:ℝ) ∂dm from (integral_zero _ _).symm]
    apply tendsto_integral_of_dominated_convergence (fun _ => (C+C)^2)
      (fun n => ((memLp_two_iff_integrable_sq ((hr n).sub hd).aestronglyMeasurable).mp
        ((hr n).sub hd)).aestronglyMeasurable)
      (integrable_const _)
    · intro n
      filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
      have h₁ := le_of_tendsto (hv x hx).norm (Eventually.of_forall (fun n => hb n x hx))
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (hb n x hx) h₁)) 2
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
    simpa using ((hv x hx).sub_const (d x)).pow 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have eq (n : ℕ) :
      ‖(hr n).toLp (r n) - hd.toLp d‖^2 = ∫ x, (r n x - d x)^2 ∂dm := by
    rw [← MemLp.toLp_sub,Lp.norm_sq_eq_integral_sq]
    apply integral_congr_ae
    filter_upwards [((hr n).sub hd).coeFn_toLp] with x hx
    rw [hx]
    rfl
  simpa only [Function.comp_def,← eq,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto _).comp he

end SingleControl.CollarWave
