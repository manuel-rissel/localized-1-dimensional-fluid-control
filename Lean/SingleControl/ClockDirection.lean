module
public import SingleControl.ClockExtra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # The extra input belongs to the physical cone -/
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

theorem direction (hφ : Inlet.Trace c φ) (hχ : Measurable χ)
    (h₀ : ⇑q₀ =ᵐ[Cone.Inlet.ds c] φ)
    (h₁ : ⇑q₁ =ᵐ[Cone.Inlet.ds c] fun y => φ y * χ (p.u y))
    (hw : Calibration.Preparation w) (ha : ∀ i x, |am i * χ x| ≤ 1) (t : ℝ) :
    (-normalShift w σ t) • q₀ + extra w σ am t • q₁ ∈ (Cone.Inlet.directions p φ).carrier := by
  apply (Cone.Inlet.mem p hφ _).mpr
  refine ⟨fun x => -normalShift w σ t + extra w σ am t * χ x,
    measurable_const.add (measurable_const.mul hχ),fun x => extra_nonneg hw (fun i => ha i x) t,?_⟩
  filter_upwards [Lp.coeFn_add ((-normalShift w σ t) • q₀) (extra w σ am t • q₁),
    Lp.coeFn_smul (-normalShift w σ t) q₀,Lp.coeFn_smul (extra w σ am t) q₁,h₀,h₁]
    with y he hr hs hp hq
  simp only [he,Pi.add_apply,hr,hs,Pi.smul_apply,hp,hq,smul_eq_mul]
  ring

theorem extra_smooth (hw : Calibration.Preparation w)
    (hd : Continuous (fun z : K × ℝ => D z.1 z.2)) (σ : Fin n → Pulse.Slot) :
    Continuous (fun z : K × ℝ => extra w σ (fun i => D z.1 (σ i).stop) z.2) := by
  unfold extra Mesh.total
  apply continuous_finsetSum
  intro i _
  exact (hd.comp (continuous_fst.prodMk (continuous_const (y := (σ i).stop)))).mul
    ((gamma_smooth hw.smooth (σ i).stop (σ i).r).continuous.comp continuous_snd)

end SingleControl.Clock
