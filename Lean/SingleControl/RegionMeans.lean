module
public import SingleControl.Theorems.ObservableSmooth
public import SingleControl.Theorems.RangeBounded

/-! # Velocity means and mixed observations on subregions

The average is the ordinary normalized vector integral for a region of
positive area. The formula extends by zero to null sets. Pairing the velocity
with the constant function one on each region gives continuity in the
velocity space. Energy and enstrophy can be included in the same observation.
-/

@[expose] public noncomputable section
namespace SingleControl.Region

open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open Theorems.Observable
open scoped ContDiff Topology

variable {Ω D : Set Plane}

def meanVelocity (D : Set Plane) (u : X Ω) : Vec :=
  (volume.real D)⁻¹ • ∫ x in D, val Ω u x

def meanVelocityL (hΩ : Bornology.IsBounded Ω) (D : Set Plane) : X Ω →L[ℝ] Vec :=
  (volume.real D)⁻¹ •
    (((ContinuousLinearMap.lsmul ℝ (E := Vec) ℝ).lpPairing
      ((volume.restrict Ω).restrict D) 2 2 (((constant_mem hΩ).restrict D).toLp _)).comp
      (restrictValue D (val Ω)))

theorem meanVelocity_linear (hΩ : Bornology.IsBounded Ω) (hD : D ⊆ Ω) (u : X Ω) :
    IntegrableOn (fun x => val Ω u x) D ∧ meanVelocityL hΩ D u = meanVelocity D u := by
  constructor
  · have : IsFiniteMeasure (volume.restrict Ω) :=
      isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
    have hi : IntegrableOn (fun x => val Ω u x) Ω :=
      (Lp.memLp (val Ω u)).integrable (by norm_num)
    exact hi.mono_set hD
  · rw [meanVelocity, ← Measure.restrict_restrict_of_subset hD, meanVelocityL, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
    refine congrArg ((volume.real D)⁻¹ • ·) (integral_congr_ae ?_)
    filter_upwards [((constant_mem hΩ).restrict D).coeFn_toLp,
      LpToLpRestrictCLM_coeFn ℝ D (val Ω u)] with x h1 hv
    simp only [ContinuousLinearMap.lsmul_apply, restrictValue, ContinuousLinearMap.comp_apply,
      h1, hv, one_smul]

theorem meanVelocity_smooth (hΩ : Bornology.IsBounded Ω) (hD : D ⊆ Ω) :
    ContDiff ℝ ∞ (meanVelocity D : X Ω → Vec) := by
  rw [← show ⇑(meanVelocityL hΩ D) = meanVelocity D from
    funext fun u => (meanVelocity_linear hΩ hD u).2]
  exact (meanVelocityL hΩ D).contDiff

variable {ι : Type} [Fintype ι] {k : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin k)

/-- Any finite linear combination of the three types of observation, with
different coefficients and regions allowed in each output component. -/
def combination (D : ι → Set Plane) (a b : ι → Y) (P : ι → Vec →L[ℝ] Y) (u : X Ω) : Y :=
  ∑ i, (kinetic (D i) u • a i + enstrophy (D i) u • b i + P i (meanVelocity (D i) u))

theorem combination_smooth (hΩ : Bornology.IsBounded Ω) {D : ι → Set Plane}
    (hD : ∀ i, D i ⊆ Ω) (a b : ι → Y) (P : ι → Vec →L[ℝ] Y) :
    ContDiff ℝ ∞ (combination D a b P : X Ω → Y) := by
  unfold combination
  apply ContDiff.sum
  intro i _
  exact (((kinetic_smooth (hD i)).smul contDiff_const).add
    ((enstrophy_smooth (hD i)).smul contDiff_const)).add
      ((P i).contDiff.comp (meanVelocity_smooth hΩ (hD i)))

variable {Γ ω₀ : Set Plane} {c : Arcs Ω Γ} {z : Plane} {a ν T b ε ζ : ℝ}
  {x : H Ω} {F : ℝ → H Ω} {U : Set (X Ω)}

/-- Both components of the local velocity mean can be matched exactly, even
when the corresponding linear measurements are dependent. -/
theorem meanVelocity_control (dom : Domain Ω Γ) (p : Densities c)
    (hsub : ω₀ ⊆ Ω) (ha : 0 < a) (hω : Interior.ClosedDisk z (3*a) ⊆ ω₀)
    (hν : 0 < ν) (hb : 0 ≤ b) (ht : b < T) (hε : 0 < ε) (hζ : 0 < ζ)
    (hx : Interior.Orthogonal Ω x) (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (v : X Ω) (hU : U ∈ 𝓝 v) (hD : D ⊆ Ω) :
    (∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ y : X Ω, Interior.Solves Ω ν T x (fun t => F t + α t • Interior.field Ω ha z) y ∧
        y ∈ U ∧ ‖y-v‖ < ε ∧ meanVelocity D y = meanVelocity D v) ∧
    (∃ (α : ℝ → ℝ) (u : Wall.Motion p p.u ν T F α) (y : X Ω),
      ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      (∫ t in (0:ℝ)..T, α t) = 0 ∧
      sSup ((fun t => |∫ s in (0:ℝ)..t, α s|) '' Icc 0 T) < ζ ∧
      u.U 0 = x ∧ u.U T = val Ω y ∧ y ∈ U ∧ ‖y-v‖ < ε ∧
      meanVelocity D y = meanVelocity D v) := by
  rw [← show ⇑(meanVelocityL dom.bounded D) = meanVelocity D from
    funext fun u => (meanVelocity_linear dom.bounded hD u).2]
  exact Theorems.RangeReduction.main_linear dom p hsub ha hω hν hb ht hε hζ hx hF v hU
    (meanVelocityL dom.bounded D)

/-- Finite mixed measurements only require surjectivity of the differential
at the target, as in the first remark. -/
theorem combination_control (dom : Domain Ω Γ) (p : Densities c)
    (hsub : ω₀ ⊆ Ω) (ha : 0 < a) (hω : Interior.ClosedDisk z (3*a) ⊆ ω₀)
    (hν : 0 < ν) (hb : 0 ≤ b) (ht : b < T) (hε : 0 < ε) (hζ : 0 < ζ)
    (hx : Interior.Orthogonal Ω x) (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (v : X Ω) (hU : U ∈ 𝓝 v) (hk : 1 ≤ k) {D : ι → Set Plane} (hD : ∀ i, D i ⊆ Ω)
    (A B : ι → Y) (P : ι → Vec →L[ℝ] Y)
    (hs : Function.Surjective (fderiv ℝ (combination D A B P) v)) :
    (∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ y : X Ω, Interior.Solves Ω ν T x (fun t => F t + α t • Interior.field Ω ha z) y ∧
        y ∈ U ∧ ‖y-v‖ < ε ∧ combination D A B P y = combination D A B P v) ∧
    (∃ (α : ℝ → ℝ) (u : Wall.Motion p p.u ν T F α) (y : X Ω),
      ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      (∫ t in (0:ℝ)..T, α t) = 0 ∧
      sSup ((fun t => |∫ s in (0:ℝ)..t, α s|) '' Icc 0 T) < ζ ∧
      u.U 0 = x ∧ u.U T = val Ω y ∧ y ∈ U ∧ ‖y-v‖ < ε ∧
      combination D A B P y = combination D A B P v) :=
  Theorems.main_theorem dom p hsub ha hω hν hb ht hε hζ hx hF v hk _ hU
    ((combination_smooth dom.bounded hD A B P).of_le (by simp)).contDiffOn hs

end SingleControl.Region
