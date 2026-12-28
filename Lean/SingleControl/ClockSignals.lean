module
public import SingleControl.ClockDirection
public import SingleControl.MeshSignalPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Realizing the train as continuous families of admissible signals -/
@[expose] public noncomputable section
namespace SingleControl.Clock
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open scoped ContDiff
set_option maxHeartbeats 700000

variable {T a b h ρ R s t x κ γ : ℝ} {n : ℕ} {i j : Fin n}
  {σ : Fin n → Pulse.Slot} {f χ : ℝ → ℝ}
  {K : Type} [TopologicalSpace K] {A : K → ℝ → ℝ} {I : Set ℝ}

open SingleControl.Signed (driftTrain wallTrain gamma gamma_smooth gamma_supported)
variable {d M : ℝ} {w : ℝ → ℝ} {am : Fin n → ℝ} {q : Pulse.Slot}
open Planar.ArcControl SingleControl.JointWall
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {φ : ℝ → ℝ} {q₀ q₁ : Cone.Rough.BoundaryData c}
  {g₀ g₁ g' : Signals c T} {L : Type} [TopologicalSpace L]
  {D : K → ℝ → ℝ}

def weights (σ : Fin n → Pulse.Slot) (f : ℝ → ℝ) (i : Fin n) := f (σ i).stop

theorem signals (hw : Calibration.Preparation w) (ha : Cone.Background T T I A)
    (hφ : Inlet.Trace c φ) (hχ : Measurable χ)
    (h₀ : ⇑q₀ =ᵐ[Cone.Inlet.ds c] φ)
    (h₁ : ⇑q₁ =ᵐ[Cone.Inlet.ds c] fun y => φ y * χ (p.u y))
    (hd : Continuous (fun z : K × ℝ => D z.1 z.2))
    (ham : ∀ k i x, |weights σ (D k) i * χ x| ≤ 1) (d : ℝ) :
    ∃ G H J : C(K,Signals c T),
      (∀ k, JointTrace c φ (program T a ρ d σ w (A k)) (G k)) ∧
      (∀ k, ∀ᵐ t ∂time T, J k t ∈ (Cone.Inlet.directions p φ).carrier) ∧
      (∀ k, ∀ᵐ t ∂time T, t ∉ region a ρ I σ w → J k t = 0) ∧
      (∀ k, ∀ᵐ t ∂time T, H k t = level T a ρ d σ (A k) t • q₀) ∧
      (∀ k, ∀ᵐ t ∂time T, (G+J) k t = H k t + extra w σ (weights σ (D k)) t • q₁) := by
  have hu : SmoothFamily (fun k => program T a ρ d σ w (A k)) :=
    program_joint ⟨fun k => (ha.valid k).smooth,ha.joint⟩ hw
  have hv : Continuous (fun z : K × ℝ => normalShift w σ z.2) :=
    (shift_smooth hw σ).continuous.comp continuous_snd
  have hl : Continuous (fun z : K × ℝ => level T a ρ d σ (A z.1) z.2) :=
    (hu.eval.sub hv).congr (fun z => add_sub_cancel_right _ _)
  have he : Continuous (fun z : K × ℝ => (-normalShift w σ z.2) • q₀ +
      extra w σ (weights σ (D z.1)) z.2 • q₁) :=
    (hv.neg.smul continuous_const).add ((extra_smooth hw hd σ).smul continuous_const)
  obtain ⟨G,hG⟩ := traces (A := fun k => program T a ρ d σ w (A k)) hφ hu.eval T
  obtain ⟨H,hH⟩ := traces (A := fun k => level T a ρ d σ (A k)) hφ hl T
  obtain ⟨J,hJ,hj⟩ := joint_on_compact (time T) isCompact_Icc
    (ae_restrict_mem measurableSet_Icc) he
  have hH' := fun k => Mesh.signal_one (hH k) h₀
  refine ⟨G,H,⟨J,hJ⟩,hG,?_,?_,hH',?_⟩
  · intro k
    filter_upwards [hj k] with t ht
    change J k t ∈ _
    rw [ht]
    exact direction hφ hχ h₀ h₁ hw (ham k) t
  · intro k
    filter_upwards [hj k] with t ht
    intro hn
    have hc : t ∉ cover w σ := fun h => hn (Or.inr h)
    have hz : normalShift w σ t = 0 :=
      by_contra fun h => hc (shift_support _ _ (subset_tsupport _ h))
    change J k t = 0
    rw [ht,hz,extra_zero hc,neg_zero,zero_smul,zero_smul,add_zero]
  intro k
  filter_upwards [hj k,hH' k,Mesh.signal_one (hG k) h₀,Lp.coeFn_add (G k) (J k)]
    with t ht hh hg he'
  change (G k + J k) t = _
  rw [he',Pi.add_apply,ht,hg,hh,show program T a ρ d σ w (A k) t =
    level T a ρ d σ (A k) t + normalShift w σ t from rfl,add_smul,neg_smul]
  abel

end SingleControl.Clock
