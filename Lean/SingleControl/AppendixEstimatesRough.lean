module
public import SingleControl.AppendixEstimatesUpper
public import Mathlib.Tactic.FieldSimp

/-! Short penetration bound without any smoothness requirement on the wall data. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Wall.Kinetic SingleControl.DriftCompare SingleControl.AppendixWall
open scoped ContDiff Topology InnerProductSpace
variable {Ω Γ : Set Plane} {κ S ρ M α R C : ℝ} {D : ℝ → Scalar Ω →L[ℝ] H Ω}
  {z : ℝ → Scalar Ω} {W : ℝ → H Ω} {φ : Plane → ℝ} {x : Plane}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)
open Real

private theorem four_bound (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hd : κ*S ≤ ρ^2) {J : ℝ} (hJ : J ≤ C*ρ) (R : ℝ) :
    M * exp (κ*S*ρ⁻¹^2 + ρ⁻¹*J) * (4 * exp (-(ρ⁻¹*R/2))) ≤
      4*M * exp (1+C-R/(2*ρ)) := by
  have hx : κ*S*ρ⁻¹^2 ≤ 1 := by field_simp; exact hd
  have hy : ρ⁻¹*J ≤ C := by field_simp; rwa [mul_comm]
  rw [mul_mul_mul_comm,mul_comm M _,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  rw [show ρ⁻¹ * R / 2 = R / (2 * ρ) by ring]
  linarith only [hx,hy]

private theorem two_sides {a b : ℝ → ℝ} (dom : Domain Ω Γ) (p : Path κ S D z W)
    (hk : 0 < κ) (hS : 0 ≤ S) (hz : z 0 = 0) (hM : 0 ≤ M)
    (hf : ∀ᵐ t ∂τ, TraceLE (z t) (cap x R M) ∧ TraceLE (-z t) (cap x R M))
    (hφ : Majorant α φ) (h₁ : ∀ y, R ≤ ‖vector y - vector x‖ → 1 ≤ φ y)
    (ha : Growth S M (growthRate κ α D) a b) :
    ∀ᵐ y ∂volume.restrict Ω, |z S y| ≤ a S * φ y := by
  have hb : ∀ t ∈ Icc 0 S, ∀ y ∈ frontier Ω, cap x R M y ≤ a t * φ y := by
    intro t ht y _
    have he := ha.lower t ht
    unfold cap
    split_ifs with h
    · exact mul_nonneg (hM.trans he) (hφ.nonneg y)
    exact he.trans (le_mul_of_one_le_right (hM.trans he) (h₁ y (le_of_not_gt h)))
  have hu := upper ha hφ p dom hk.le hS hM hz (hf.mono fun _ h => h.1) hb
  have hl := upper ha hφ p.neg dom hk.le hS hM (by simp [hz]) (hf.mono fun _ h => h.2) hb
  have hh : ∀ᵐ y ∂volume.restrict Ω, |z S y| ≤ a S * φ y := by
    filter_upwards [hu,hl,Lp.coeFn_neg (z S)] with y h₁ h₂ h₃
    rw [Pi.neg_apply,h₃,Pi.neg_apply] at h₂
    exact abs_le'.mpr ⟨h₁,h₂⟩
  exact hh

private theorem growth_for_drift (hκ : 0 ≤ κ) (hS : 0 ≤ S) (hM : 0 ≤ M)
    (hα : 0 ≤ α) (hm : MemLp D 2 τ) :
    ∃ a b, Growth S M (growthRate κ α D) a b ∧
      a S = M * exp (κ*S*α^2 + α * (∫ t in (0:ℝ)..S, ‖D t‖)) := by
  rw [← rate_integral hS hm]
  apply growth _ _ hS hM
  · exact (memLp_const (κ*α^2)).add (hm.norm.const_mul α)
  intro t
  exact add_nonneg (mul_nonneg hκ (sq_nonneg _)) (mul_nonneg hα (norm_nonneg _))

/-- The time origin is the start of the passage. The L² multiplier norm of D t
is the spatial essential bound used in the drift budget. -/
theorem pass_barrier {c : ℝ} (dom : Domain Ω Γ) (p : Path κ S D z W)
    (hk : 0 < κ) (hS : 0 ≤ S) (hz : z 0 = 0) (hM : 0 ≤ M)
    (hf : ∀ᵐ t ∂τ, TraceLE (z t) (cap x R M) ∧ TraceLE (-z t) (cap x R M))
    (hρ : 0 < ρ) (hd : κ*S ≤ ρ^2) (hD : (∫ t in (0:ℝ)..S, ‖D t‖) ≤ C*ρ)
    (hx : x ∈ Ω)
    (hc : PointValue (z S) x c) :
    |c| ≤ 4*M * exp (1+C-R/(2*ρ)) := by
  obtain ⟨φ,hφ,h₀,h₁⟩ := four_axes (inv_nonneg.mpr hρ.le) x R
  obtain ⟨a,b,ha,he⟩ := growth_for_drift hk.le hS hM (inv_nonneg.mpr hρ.le) p.bound
  have hh := two_sides dom p hk hS hz hM hf hφ h₁ ha
  refine (hc.le (φ := fun y => a S * φ y) dom hx (continuous_const.mul hφ.smooth.continuous) hh).trans ?_
  rw [he,h₀]
  exact four_bound hρ hM hd hD R

end SingleControl.AppendixEstimates.Passage
