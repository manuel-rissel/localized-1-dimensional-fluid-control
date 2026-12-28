module

public import Boundary.NeumannFlux

/-!
# Orthogonality through the pole

The change of coordinates z ↦ k + z / |z|² reverses orientation. In the
open half-plane the second column of its derivative is the negative quarter-turn
of its first column. The conformal derivative of the main chart commutes
with the quarter-turn. Continuity carries the resulting identity for the
reciprocal chart to the whole real axis, including the pole.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary.HalfPlane
open Set Spatial Filter
open scoped Topology

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {H : Plane → ℝ}

omit spatialPair in
theorem commute_turn (D : Plane →L[ℝ] Plane)
    (e : D (0,1) = Transit.turn (D (1,0))) (v : Plane) :
    D (-Transit.turn v) = -Transit.turn (D v) := by
  have linear (w : Plane) :
      D w = w.1 • D (1,0) + w.2 • Transit.turn (D (1,0)) := by
    rw [← e,← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp
  rw [linear (-Transit.turn v),linear v]
  ext <;> simp [Transit.turn]
  ring

/-- The derivative in the horizontal direction of the reciprocal map. -/
def firstColumn (a b : ℝ) : Plane :=
  ((b^2-a^2)/(a^2+b^2)^2,(-2*a*b)/(a^2+b^2)^2)

omit spatialPair in
theorem horizontal_inversion (k a b : ℝ) (hb : 0 < b) :
    HasDerivAt (fun x => invertAt k (x,b)) (firstColumn a b) a := by
  have hr : a^2+b^2 ≠ 0 := by positivity
  have hx := hasDerivAt_id' a
  have hy := hasDerivAt_const a b
  have h := (hx.pow 2).add (hy.pow 2)
  have hp := ((hx.div h hr).const_add k).prodMk (hy.div h hr)
  simp only [invertAt,affine,inversion,mul_one]
  apply hp.congr_deriv
  ext <;> simp [firstColumn] <;> ring

omit spatialPair in
theorem vertical_inversion (k a b : ℝ) (hb : 0 < b) :
    HasDerivAt (fun y => invertAt k (a,y)) (-Transit.turn (firstColumn a b)) b := by
  have hr : a^2+b^2 ≠ 0 := by positivity
  have hx := hasDerivAt_const b a
  have hy := hasDerivAt_id' b
  have h := (hx.pow 2).add (hy.pow 2)
  have hp := ((hx.div h hr).const_add k).prodMk (hy.div h hr)
  simp only [invertAt,affine,inversion,mul_one]
  apply hp.congr_deriv
  ext <;> simp [firstColumn,Transit.turn] <;> ring

namespace LogChart

variable (d : LogChart c H)

theorem reciprocal_interior (h : d.Oriented) (a b : ℝ) (hb : 0 < b) :
    fderiv ℝ d.G (a,b) (0,1) = -Transit.turn (fderiv ℝ d.G (a,b) (1,0)) := by
  let D := fderiv ℝ d.F (invertAt d.k (a,b))
  have hF : HasFDerivAt d.F D (invertAt d.k (a,b)) :=
    (d.regular.differentiable (by simp) _).hasFDerivAt
  have hG := (d.pole.differentiable (by simp) (a,b)).hasFDerivAt
  have dx : HasDerivAt (fun x => d.G (x,b)) (D (firstColumn a b)) a := by
    apply (hF.comp_hasDerivAt (f := fun x => invertAt d.k (x,b)) a
      (horizontal_inversion _ _ _ hb)).congr_of_eventuallyEq
    exact Eventually.of_forall fun x => d.overlap (x,b) hb.le
      (fun e => hb.ne' (congrArg Prod.snd e))
  have dy : HasDerivAt (fun y => d.G (a,y)) (D (-Transit.turn (firstColumn a b))) b := by
    apply (hF.comp_hasDerivAt (f := fun y => invertAt d.k (a,y)) b
      (vertical_inversion _ _ _ hb)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hb] with y hy
    exact d.overlap (a,y) hy.le (fun e => hy.ne' (congrArg Prod.snd e))
  have hx := hG.comp_hasDerivAt a ((hasDerivAt_id' a).prodMk (hasDerivAt_const a b))
  have hy := hG.comp_hasDerivAt b ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b))
  rw [hx.unique dx,hy.unique dy]
  have hi : invertAt d.k (a,b) ∈ upper :=
    (affine_bij one_pos d.k).mapsTo (inversion_bij.mapsTo hb)
  exact commute_turn D (h.conformal _ hi) _

theorem reciprocal_wall (h : d.Oriented) (a : ℝ) :
    fderiv ℝ d.G (a,0) (0,1) = -Transit.turn (fderiv ℝ d.G (a,0) (1,0)) := by
  have hc := d.pole.continuous_fderiv (by simp)
  have h₁ : Continuous (fun b : ℝ => fderiv ℝ d.G (a,b) (0,1)) :=
    (hc.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have h₂ : Continuous (fun b : ℝ => -Transit.turn (fderiv ℝ d.G (a,b) (1,0))) := by
    have he : Continuous (fun b : ℝ => fderiv ℝ d.G (a,b) (1,0)) :=
      (hc.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
    exact (he.snd.neg.prodMk he.fst).neg
  have he : (fun b : ℝ => fderiv ℝ d.G (a,b) (0,1)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun b => -Transit.turn (fderiv ℝ d.G (a,b) (1,0))) := by
    filter_upwards [self_mem_nhdsWithin] with b hb using d.reciprocal_interior h a b hb
  exact tendsto_nhds_unique
    ((h₁.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.congr' he)
    (h₂.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto

theorem compatible (h : d.Oriented) : d.Compatible := by
  refine ⟨fun y hy => h.chart y ?_,fun a _ => ⟨-1,by norm_num,?_⟩⟩
  · exact ⟨lt_of_lt_of_le (by norm_num) hy.1,hy.2.trans_lt (by norm_num)⟩
  · rw [neg_one_smul]
    exact d.reciprocal_wall h a

end LogChart
end LocalizedBoundary.HalfPlane
