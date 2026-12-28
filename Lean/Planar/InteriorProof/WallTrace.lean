module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.WallSpace
public import Planar.InteriorProof.Convection

/-!
# Tangential traces of the reconstructed test velocities

The stream function vanishes along the full curve, hence the field
is tangent. Projecting onto the unit tangent preserves squared speed.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff

variable {Ω Γ D : Set Plane} {dom : Domain Ω Γ}

def WallGeometry.speed (G : WallGeometry Ω) (t : WallParameter) :=
  Real.sqrt (Profile.sq (deriv G.γ t.val))

theorem WallGeometry.speed_pos (G : WallGeometry Ω) (t : WallParameter) :
    0 < G.speed t := by
  apply Real.sqrt_pos_of_pos
  have h := G.immersion t.val
  generalize deriv G.γ t.val = v at h ⊢
  unfold Profile.sq
  by_cases ha : v.1 = 0
  · have hb : v.2 ≠ 0 := fun he => h (Prod.ext ha he)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)

theorem WallGeometry.speed_continuous (G : WallGeometry Ω) : Continuous G.speed := by
  have h := (G.regular.continuous_deriv le_rfl).comp
    (continuous_subtype_val (p := fun t : ℝ => t ∈ Icc (-Real.pi) Real.pi))
  exact ((h.fst.pow 2).add (h.snd.pow 2)).sqrt

namespace Tests

def tangential (G : WallGeometry Ω) (u : tests dom D) (t : WallParameter) : ℝ :=
  Transit.dot (deriv G.γ t.val) (field u (G.γ t.val)) / G.speed t

theorem tangential_continuous (G : WallGeometry Ω) (u : tests dom D) :
    Continuous (tangential G u) := by
  have h : Continuous (fun t : WallParameter => deriv G.γ t.val) :=
    (G.regular.continuous_deriv le_rfl).comp continuous_subtype_val
  have k : Continuous (fun t : WallParameter => field u (G.γ t.val)) :=
    (field_smooth u).continuous.comp (G.regular.continuous.comp continuous_subtype_val)
  apply Continuous.div _ G.speed_continuous (fun t => (G.speed_pos t).ne')
  exact (h.fst.mul k.fst).add (h.snd.mul k.snd)

theorem tangential_mem (G : WallGeometry Ω) (u : tests dom D) :
    MemLp (tangential G u) 2 angularMeasure :=
  (tangential_continuous G u).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def τ (G : WallGeometry Ω) : tests dom D →ₗ[ℝ] Lp ℝ 2 angularMeasure where
  toFun u := (tangential_mem G u).toLp _
  map_add' u v := by
    apply Lp.ext
    refine (tangential_mem G (u+v)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    refine EventuallyEq.trans ?_ ((tangential_mem G u).coeFn_toLp.add
      (tangential_mem G v).coeFn_toLp).symm
    filter_upwards with t
    simp only [tangential, field_add u v (G.onWall t.val).1,Pi.add_apply,map_add,add_div]
  map_smul' a u := by
    apply Lp.ext
    refine (tangential_mem G (a • u)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul a _).symm
    filter_upwards [(tangential_mem G u).coeFn_toLp] with t ht
    rw [Pi.smul_apply,ht]
    simp only [tangential,field_smul u a (G.onWall t.val).1,Pi.smul_apply,
      map_smul,smul_eq_mul,mul_div_assoc]

theorem τ_ae (G : WallGeometry Ω) (u : tests dom D) :
    ⇑(τ G u) =ᵐ[angularMeasure] tangential G u :=
  (tangential_mem G u).coeFn_toLp

theorem area_zero (G : WallGeometry Ω) (u : tests dom D) (t : ℝ) :
    Transit.area (field u (G.γ t)) (deriv G.γ t) = 0 := by
  have he : stream u ∘ G.γ = fun _ => 0 := funext fun s => zero_boundary u _ (G.onWall s)
  have hh := ((smooth u).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (G.regular.differentiable (by simp) t).hasDerivAt
  rw [he] at hh
  have hz := hh.unique (hasDerivAt_const t (0 : ℝ))
  rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates] at hz
  simp only [smul_eq_mul] at hz
  unfold Transit.area field Extension.field
  dsimp
  linarith

theorem trace_sq (G : WallGeometry Ω) (u : tests dom D) :
    ∀ᵐ t ∂angularMeasure, (τ G u t)^2 = Profile.sq (field u (G.γ t.val)) := by
  filter_upwards [τ_ae G u] with t ht
  rw [ht,tangential,div_pow,div_eq_iff (pow_ne_zero 2 (G.speed_pos t).ne')]
  have hn (v : Plane) : 0 ≤ Profile.sq v := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [WallGeometry.speed,Real.sq_sqrt (hn _)]
  have hz := area_zero G u t.val
  generalize field u (G.γ t.val) = x, deriv G.γ t.val = y at hz ⊢
  simp [Transit.area] at hz
  simp [Profile.sq,Transit.dot]
  linear_combination -(x.1 * y.2 - y.1 * x.2) * hz

end Tests
end Planar.Interior
