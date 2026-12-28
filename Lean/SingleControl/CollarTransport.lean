module

public import SingleControl.CollarSelection
public import SingleControl.SignedImpulse
public import SingleControl.PulseMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The physical survivor map acts on vorticities by a measure-preserving transport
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

variable {S : Set Plane} {G₀ : Plane → Plane} {C₀ : Inlet.Fibre p t → Prop}

open MeasureTheory
variable {v₀ : Cut.Passage Ω}

theorem restricted_area (hu : Signed.Transports v₀ G₀ S) :
    MeasurePreserving G₀ (volume.restrict S) (volume.restrict v₀.active) := by
  have he : G₀ ⁻¹' v₀.active = S := Set.ext hu.survives
  rw [← he]
  exact hu.area.restrict_preimage v₀.meas

theorem transported (hu : Signed.Transports v₀ G₀ S) (ho : IsOpen Ω) (z : Scalar Ω) :
    Motion.Moves S v₀.active G₀ z (v₀.operator ho z) := by
  refine ⟨?_,?_⟩
  · have ht : ⇑(v₀.act ho z) =ᵐ[volume.restrict v₀.active] v₀.apply z :=
      (v₀.act_ae ho z).filter_mono
        (ae_mono (Measure.restrict_mono hu.inside le_rfl))
    filter_upwards [(restricted_area hu).quasiMeasurePreserving.ae_eq_comp ht,
      ae_restrict_mem hu.meas] with x hx hs
    change v₀.act ho z (G₀ x) = _
    exact hx.trans (by simp [Cut.Passage.apply,(hu.survives _).mpr hs,hu.left x])
  filter_upwards [v₀.act_ae ho z] with y hy
  intro hn
  change v₀.act ho z y = _
  rw [hy]
  exact Set.indicator_of_notMem hn _

theorem calibrated_moves (hu : Signed.Transports v₀ G₀ S) (he : interior (closure Ω) = Ω)
    (hM : 1 ≤ M) (hd : ∀ x ∈ S, dist (G₀ x) x ≤ M*h) :
    Calibration.Moves (closure Ω) S G₀ h M ∧ Motion.Step Ω S v₀.active G₀ (M*h) := by
  have hv : MapsTo G₀ S Ω := fun _ hx => hu.inside ((hu.survives _).mpr hx)
  exact ⟨⟨hM,hu.meas,hu.cont.measurable,by rw [he]; exact hu.input,
    by rw [he];exact hv,fun x hx => by rw [← dist_eq_norm]; exact hd x hx⟩,
    ⟨hu.input,hu.inside,hu.meas,restricted_area hu,fun x hx => by rw [dist_comm]; exact hd x hx⟩⟩

end SingleControl.CollarWave
