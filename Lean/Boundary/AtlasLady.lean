module

public import Boundary.AtlasEmbedding
public import Boundary.SquareGraph
public import PDE.Analysis.MeasureTheory.LpNorm

/-!
# Scalar Ladyzhenskaya inequality up to a smooth wall

The square of an H¹ function lies in `W^{1,1}`. In two dimensions the latter
space embeds in L², so squaring the resulting estimate controls the
fourth power of the original function. No trace condition is needed.
-/

@[expose] public section
namespace LocalizedBoundary
open MeasureTheory SobolevSpace SobolevSpace.Boundary SobolevSpace.GraphSpace
open scoped Sobolev

local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Set V}
local notation "μ" => volume.restrict Ω

private theorem fourth_of_square {v z : V → ℝ} {D : ℝ}
    (hz : MemLp z 2 μ) (he : z =ᵐ[μ] fun x => v x ^ 2)
    (hd : (eLpNorm z 2 μ).toReal ≤ D) :
    IntegrableOn (fun x => ‖v x‖ ^ 4) Ω ∧ (∫ x in Ω, ‖v x‖ ^ 4) ≤ D^2 := by
  have h4 : (fun x => z x ^ 2) =ᵐ[μ] fun x => ‖v x‖ ^ 4 := by
    filter_upwards [he] with x hx
    rw [hx, Real.norm_eq_abs, show (4:ℕ) = 2*2 by rfl, pow_mul, sq_abs]
  refine ⟨((memLp_two_iff_integrable_sq hz.aestronglyMeasurable).mp hz).congr h4, ?_⟩
  rw [← integral_congr_ae h4, hz.integral_sq_eq_lpNorm_sq, ← toReal_eLpNorm]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hd 2

/-- A single interpolation constant works for every scalar field with
a weak L² gradient on this domain. -/
theorem atlas_lady (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : HasContDiffGraphBoundary 2 Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : V → ℝ) (G : V → V),
      MemLp v 2 μ → MemLp G 2 μ →
      (∀ i, HasWeakDerivativeOn Ω [i] v (fun x => G x i)) →
      IntegrableOn (fun x => ‖v x‖ ^ 4) Ω ∧
      (∫ x in Ω, ‖v x‖ ^ 4) ≤ (C * (eLpNorm v 2 μ).toReal *
        ((eLpNorm v 2 μ).toReal + (eLpNorm G 2 μ).toReal))^2 := by
  obtain ⟨C,hC,hbnd⟩ := atlas_embedding ho hb hg
  refine ⟨C * 4, by positivity, ?_⟩
  intro v G hv hG hd
  obtain ⟨U,he,hU⟩ := square_graph ho v G hv hG hd
  obtain ⟨hm,hn⟩ := hbnd U
  exact fourth_of_square hm he (hn.trans ((mul_le_mul_of_nonneg_left hU hC).trans_eq (by ring)))

end LocalizedBoundary
