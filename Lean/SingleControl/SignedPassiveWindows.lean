module
public import SingleControl.SignedPassiveModulation
public import SingleControl.CollarTiles
public import SingleControl.SignedApplied
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform spatial and temporal constants before choosing the mesh -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Cone.Passive
open Planar.WallData (read read_ae)
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {Y : Plane → Plane} {ζ : Plane → ℝ} {M : Scalar Ω →L[ℝ] H Ω}
  {Y₀ : H Ω} {L δ ρ e t : ℝ} {b ψ φ : ℝ → ℝ}
  {A E : Set Plane} {f : Frame L} {c : Arcs (interior A) Γ} {p : Densities c}
  {dom : Domain (interior A) Γ} {a : Setup f c p ψ}

variable {ι : Type} [Fintype ι] {u : ι → ℝ} {g : ι → ℝ → ℝ} {q : ℝ → ℝ}
    {prep : Calibration.Preparation b} {T B B₁ K O R M C d h ℓ : ℝ}
    {gain lo hi τ r : ℝ} {V : Plane → Plane}


def frozen (d : ℝ) (g : ι → ℝ → ℝ) (i : ι) := d • g i

theorem frozen_wall (d : ℝ) (g : ι → ℝ → ℝ) : Calibration.wall (frozen d g) =
    d • Calibration.wall g := by
  funext s
  simp only [Calibration.wall,frozen,Pi.smul_apply,Finset.smul_sum]

theorem frozen_windows (hw : Calibration.Windows L ℓ B₁ q u g)
    (hO : 1 ≤ O) (hd : |d| ≤ O) :
    Calibration.Windows L ℓ (O*B₁) q u (frozen d g) := by
  have hp := hw.width
  have hn := hw.nn
  have hh : 0 ≤ O := zero_le_one.trans hO
  have hu := CollarWave.windows_mono hw (le_mul_of_one_le_left hn hO)
  have hs (i : ι) : tsupport (frozen d g i) ⊆ tsupport (g i) :=
    tsupport_smul_subset_right (fun _ => d) (g i)
  refine ⟨hw.period,hp,hu.nn,fun i => (hw.smooth i).const_smul d,
    fun i x => by rw [frozen,Pi.smul_apply,Pi.smul_apply,hw.periodic i],
    fun s i j hi hj => hw.unique s i j (hs i hi) (hs j hj),hu.level,
    fun i s hx => hu.close i s (hs i hx),?_,?_,?_⟩
  · intro i s
    rw [frozen,Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul hd (hw.amplitude i s) (abs_nonneg _) hh
  · intro i s
    rw [frozen,deriv_const_smul_field,smul_eq_mul,abs_mul,mul_div_assoc]
    exact mul_le_mul hd (hw.slope i s) (abs_nonneg _) hh
  intro i s
  have he : deriv (d • g i) = d • deriv (g i) := by
    funext x
    rw [deriv_const_smul_field,Pi.smul_apply]
  rw [frozen,he,deriv_const_smul_field,smul_eq_mul,abs_mul,mul_div_assoc]
  exact mul_le_mul hd (hw.curvature i s) (abs_nonneg _) hh

end SingleControl.Signed
