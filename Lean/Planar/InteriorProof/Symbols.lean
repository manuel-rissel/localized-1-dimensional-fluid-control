module

public import Planar.InteriorProof.Transform
public import Planar.InteriorProof.WallExponential

/-!
# Exponential tests of the vorticity interaction

Moving the second stream produces a function of the centre. Each of
its four terms is a scalar convolution. Differentiation of the second
factor multiplies its transform by the corresponding symbol.
-/
@[expose] public noncomputable section
namespace Planar.Interior.Shifts
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Moments
open scoped Topology ContDiff
variable {H f g k : Plane → ℝ}

local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

def paired (H g f : Plane → ℝ) :=
  response (H * part e₁ g) (part e₂ (lap f)) -
  response (H * part e₂ g) (part e₁ (lap f)) +
  response (H * part e₂ (lap g)) (part e₁ f) -
  response (H * part e₁ (lap g)) (part e₂ f)

def factor (L : Dual) (H g : Plane → ℝ) :=
  transform L (H * part e₁ g) * (L e₂ * symbol (-L)) -
  transform L (H * part e₂ g) * (L e₁ * symbol (-L)) +
  transform L (H * part e₂ (lap g)) * L e₁ -
  transform L (H * part e₁ (lap g)) * L e₂

theorem paired_transform (L : Dual) (hi : LocallyIntegrable H volume)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    Continuous (paired H g f) ∧ HasCompactSupport (paired H g f) ∧
      transform L (paired H g f) = factor L H g * transform (-L) f := by
  obtain ⟨a,b,c⟩ := response_spec L hi (part_smooth e₁ hg).continuous
    (part_compact _ hc) (part_smooth e₂ (lap_smooth hf)).continuous
    (part_compact _ (lap_compact hs))
  obtain ⟨d,e,h⟩ := response_spec L hi (part_smooth e₂ hg).continuous
    (part_compact _ hc) (part_smooth e₁ (lap_smooth hf)).continuous
    (part_compact _ (lap_compact hs))
  obtain ⟨j,l,m⟩ := response_spec L hi (part_smooth e₂ (lap_smooth hg)).continuous
    (part_compact _ (lap_compact hc)) (part_smooth e₁ hf).continuous (part_compact _ hs)
  obtain ⟨n,p,q⟩ := response_spec L hi (part_smooth e₁ (lap_smooth hg)).continuous
    (part_compact _ (lap_compact hc)) (part_smooth e₂ hf).continuous (part_compact _ hs)
  have hsub {u v : Plane → ℝ} (u₁ : Continuous u) (u₂ : HasCompactSupport u)
      (v₁ : Continuous v) (v₂ : HasCompactSupport v) :
      transform L (u-v) = transform L u - transform L v := by
    simp only [transform,Pi.sub_apply,mul_sub]
    exact integral_sub (integrable_weight L u₁ u₂) (integrable_weight L v₁ v₂)
  have hadd {u v : Plane → ℝ} (u₁ : Continuous u) (u₂ : HasCompactSupport u)
      (v₁ : Continuous v) (v₂ : HasCompactSupport v) :
      transform L (u+v) = transform L u + transform L v := by
    simp only [transform,Pi.add_apply,mul_add]
    exact integral_add (integrable_weight L u₁ u₂) (integrable_weight L v₁ v₂)
  have s := (a.sub d).add j
  have t := (b.sub e).add l
  refine ⟨s.sub n,t.sub p,?_⟩
  rw [paired,hsub s t n p,hadd (a.sub d) (b.sub e) j l,hsub a b d e,c,h,m,q,
    transform_part _ _ (lap_smooth hf) (lap_compact hs),
    transform_part _ _ (lap_smooth hf) (lap_compact hs),transform_lap _ hf hs,
    transform_part _ _ hf hs,transform_part _ _ hf hs,factor]
  simp only [neg_apply]
  ring

/-- A one-sign seed detects the full interaction against the fixed stream. -/
theorem paired_zero (hi : LocallyIntegrable H volume)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hk : ContDiff ℝ ∞ k) (ht : HasCompactSupport k)
    (hn : ∀ x, k x ≤ 0) (h₀ : k 0 < 0) (hz : paired H g k = 0)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : paired H g f = 0 := by
  obtain ⟨hu,hv,_⟩ := paired_transform 0 hi hg hc hf hs
  apply exp_unique hu hv
  intro L
  have h := (paired_transform L hi hg hc hk ht).2.2
  rw [hz,show transform L 0 = 0 by simp [transform],eq_comm] at h
  have he := (mul_eq_zero.mp h).resolve_right
    (transform_neg (-L) hk.continuous ht hn h₀).ne
  exact (paired_transform L hi hg hc hf hs).2.2.trans (by rw [he,zero_mul])

end Planar.Interior.Shifts
