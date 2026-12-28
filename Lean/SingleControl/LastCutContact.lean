module
public import SingleControl.LastCutClock
public import Boundary.GrazingWall
public import Boundary.LastWall
public import Boundary.ExactRead
public import Boundary.ReferenceLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Terminal labels of the outward orbit -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}
local notation "μ" => volume.restrict Ω


variable (g : Switched.Generator Z A)
    (hg : ContDiff ℝ ∞ (fun p : ℝ × Plane => g.Φ p.1 p.2))


theorem clock_covers (hL : 0 ≤ L) {y : Plane} :
    y ∈ finalSet g Ω L ↔ ∀ t ∈ Icc (0:ℝ) 1, g.Φ (clock L t-clock L 1) y ∈ Ω := by
  rw [clock_one]
  constructor
  · intro h t ht
    obtain ⟨ha,hb⟩ := clock_mem hL ht
    rw [← neg_sub]
    exact h _ ⟨by linarith,by linarith⟩
  intro h t ht
  have hcov := intermediate_value_Icc zero_le_one (clock_smooth L).continuous.continuousOn
  rw [clock_zero,clock_one] at hcov
  obtain ⟨r,hr,he⟩ := hcov (show L-t ∈ Icc 0 L from ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  specialize h r hr
  rw [he,sub_sub_cancel_left] at h
  exact h

theorem cut_contact (dom : Domain Ω Γ) (hL : 0 < L) :
    ∀ᵐ y ∂μ, let γ := fun r => g.Φ (clock L r-clock L 1) y
    γ 0 ∉ frontier Ω ∧ ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ frontier Ω →
      ∃ ρ : Plane → ℝ, ContDiff ℝ ∞ ρ ∧
        (∀ᶠ z in 𝓝 (γ t), z ∈ Ω ↔ ρ z < 0) ∧
        HasDerivAt (ρ ∘ γ) (deriv (ρ ∘ γ) t) t ∧ deriv (ρ ∘ γ) t ≠ 0 := by
  have hstart := (g.area (-L)).quasiMeasurePreserving.ae (g.transverse_ae dom)
  filter_upwards [ae_restrict_of_ae hstart,ae_restrict_of_ae (g.transverse_ae dom)]
    with y hs he
  intro γ
  have h₀ : γ 0 ∉ frontier Ω := by
    dsimp only [γ]
    rw [clock_zero,clock_one,zero_sub]
    exact hs.1
  refine ⟨h₀,?_⟩
  intro t ht hw
  have h₁ : γ 1 ∉ frontier Ω := by simpa only [γ,sub_self,g.identity] using he.1
  have hi : t ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne ht.1 (fun h => h₀ (h.symm ▸ hw)),lt_of_le_of_ne ht.2 (fun h => h₁ (h ▸ hw))⟩
  obtain ⟨ρ,hρ,hdef,hv⟩ := he.2 (clock L t-clock L 1) hw
  have hd := ((hρ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
    (track_deriv g (L := L) 1 t y)
  refine ⟨ρ,hρ,hdef,hd.differentiableAt.hasDerivAt,?_⟩
  rw [hd.deriv,map_smul,smul_eq_mul]
  exact mul_ne_zero (mul_pos hL (Profiles.ρ_pos t hi)).ne' hv

end SingleControl.Cut
