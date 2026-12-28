module

public import SingleControl.CollarEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Gradient estimate for the zero-trace Dirichlet correction
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

variable {ψ φ : Plane → ℝ} {L R δ h : ℝ} {Ω E : Set Plane} {f : Frame L}

theorem linear_gradient (a : ℝ) (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ) :
    fderiv ℝ (a • (ψ - φ)) = a • (fderiv ℝ ψ - fderiv ℝ φ) := by
  funext x
  exact ((((hψ.differentiable (by simp) x).hasFDerivAt.sub
    (hφ.differentiable (by simp) x).hasFDerivAt).const_smul a)).fderiv

theorem linear_laplace (a : ℝ) (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ) (x : Plane) :
    laplace (a • (ψ - φ)) x = a * (laplace ψ x - laplace φ x) := by
  have h₁ := ((hψ.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x).hasFDerivAt
  have h₂ := ((hφ.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x).hasFDerivAt
  have he := ((h₁.sub h₂).const_smul a).fderiv
  simp only [laplace,Hess,linear_gradient a hψ hφ,he,smul_apply,
    sub_apply,smul_eq_mul]
  ring

theorem linear_velocity (a : ℝ) (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ) (x : Plane) :
    velocity (a • (ψ - φ)) x = a • (velocity ψ x - velocity φ x) := by
  simp only [velocity,rotate,linear_gradient a hψ hφ,Pi.smul_apply,Pi.sub_apply,smul_apply,
    sub_apply,smul_eq_mul]
  ext <;> simp
  ring

theorem eventually_small : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioc (0:ℝ) 1 :=
  mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨1,zero_lt_one,Subset.rfl⟩

namespace Profile
variable (p : Profile L R)

theorem dirichlet (b : Band f Ω E δ R) (g : Switched.Stream) (hg : g.Harmonic Ω)
    (hw : ∀ s, g.ψ (f.point s) = h^2 * p.S s * p.X (p.Q s/h)) :
    Stream (closure Ω) (p.source f h) ((h^2)⁻¹ • (p.physical f h - g.ψ)) := by
  refine ⟨((contDiff_const (c := (h^2)⁻¹)).smul
    ((p.smooth_physical b h).sub g.smooth)).of_le (by simp),?_,?_⟩
  · rw [b.tube.wall]
    rintro _ ⟨s,rfl⟩
    simp [p.wall b,hw]
  · rw [b.regular]
    intro x hx
    have he : laplace g.ψ x = 0 := hg x hx
    rw [linear_laplace _ (p.smooth_physical b h) g.smooth,he,source,sub_zero,div_eq_inv_mul]

theorem correction (b : Band f Ω E δ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ g : Switched.Stream, g.Harmonic Ω →
      (∀ s, g.ψ (f.point s) = h^2 * p.S s * p.X (p.Q s/h)) →
      ∀ x ∈ Ω, ‖Extension.field g.ψ x - Extension.field (p.physical f h) x‖ ≤ M*h^2 := by
  obtain ⟨c,hc⟩ := p.rate
  obtain ⟨K,hK,hk⟩ := p.envelope b hc
  obtain ⟨M,hM,hb⟩ := b.tube.velocity_estimate K hK
  have ht : Tendsto (fun h => h/c) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).div_const c
    filter_upwards [eventually_small] with h hh
    exact div_pos hh.1 hc.1
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_small,ht.eventually hb] with h hh h₁
  intro g hg hw x hx
  have he := h₁ _ _ (hk h hh) (p.dirichlet b g hg hw) x (b.regular.symm ▸ hx)
  rw [linear_velocity _ (p.smooth_physical b h) g.smooth,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (sq_pos_of_pos hh.1)),inv_mul_le_iff₀ (sq_pos_of_pos hh.1)] at he
  rw [norm_sub_rev,mul_comm]
  exact he

end Profile
end SingleControl.CollarWave
