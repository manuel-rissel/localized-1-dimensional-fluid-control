module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Interior
public import Planar.WallRange

/-!
# Mixed trace moments and admissibility with prescribed point values

The mixed trace form in the constrained range argument is defined on square-integrable classes.
The correction preserves any finite list of linear constraints.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior

open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff

section Wall
variable {S Y : Type*} [TopologicalSpace S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem mixed_integrable (b : C(S,Y)) (f g : Lp ℝ 2 μ) :
    Integrable (fun x => (f x * g x) • b x) μ := by
  have h := (Lp.memLp f).integrable_mul (Lp.memLp g)
  have hb := b.continuous.integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  refine (h.norm.mul_const ‖b‖).mono'
    (h.aestronglyMeasurable.smul hb.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (b.norm_coe_le_norm x) (norm_nonneg _)

/-- The mixed moment of two traces. -/
def mixedWall (b : C(S,Y)) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ →ₗ[ℝ] Y := by
  let m (f g : Lp ℝ 2 μ) := ∫ x, (f x * g x) • b x ∂μ
  have symm (f g) : m f g = m g f := by
    apply integral_congr_ae
    filter_upwards with x
    rw [mul_comm]
  have add (f g h) : m (f+g) h = m f h + m g h := by
    unfold m
    rw [← integral_add (mixed_integrable b f h) (mixed_integrable b g h)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with x hx
    simp only [hx,Pi.add_apply,add_mul,add_smul]
  have smul (c : ℝ) (f g) : m (c • f) g = c • m f g := by
    unfold m
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with x hx
    simp only [hx,Pi.smul_apply,smul_eq_mul,mul_assoc,smul_smul]
  exact LinearMap.mk₂ ℝ m add smul
    (fun f g h => by rw [symm,add,symm g,symm h])
    (fun c f g => by rw [symm,smul,symm g])

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def traceForm (b : C(S,Y)) (τ : V →ₗ[ℝ] Lp ℝ 2 μ) : V →ₗ[ℝ] V →ₗ[ℝ] Y :=
  (mixedWall b).compl₁₂ τ τ

theorem traceForm_self (b : C(S,Y)) (τ : V →ₗ[ℝ] Lp ℝ 2 μ) (u : V) :
    traceForm b τ u u = wallQ b (τ u) := by
  change (∫ x, (τ u x * τ u x) • b x ∂μ) = _
  simp only [wallQ,pow_two]

variable [T2Space S] [Nonempty S] [NullSingletonClass μ] [μ.IsOpenPosMeasure]
    [FiniteDimensional ℝ Y]
    {D Z : Type*} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]

/-- Both admissible fields can be chosen with exactly the point data
of the original field. No continuity on the trace space is required of P. -/
theorem split_preserving (b : C(S,Y)) (h0 : (∫ x, b x ∂μ) = 0)
    (hs : Submodule.span ℝ (range b) = ⊤)
    (τ : V →ₗ[ℝ] Lp ℝ 2 μ) (O : Lp ℝ 2 μ →ₗ[ℝ] D)
    (hd : LinearMap.ker O ≤ (LinearMap.range τ).topologicalClosure)
    (P : V →ₗ[ℝ] Z) (x : V) :
    ∃ u v : V, wallQ b (τ u) = 0 ∧ wallQ b (τ v) = 0 ∧
      u + v = x + x ∧ P u = P x ∧ P v = P x := by
  let Q := traceForm b τ
  let R := (Q x + Q.flip x).prod P
  have : FiniteDimensional ℝ (V ⧸ LinearMap.ker R) := R.quotKerEquivRange.symm.finiteDimensional
  obtain ⟨y,hy,hq⟩ := wall_range b h0 hs Q τ O hd (traceForm_self b τ)
    (LinearMap.ker R) (-Q x x)
  have he : (Q x y + Q y x, P y) = (0,0) := LinearMap.mem_ker.mp hy
  obtain ⟨hxy,hpy⟩ := Prod.mk.inj he
  refine ⟨x+y,x-y,?_,?_,by abel,by rw [map_add,hpy,add_zero],by rw [map_sub,hpy,sub_zero]⟩
  · rw [← traceForm_self]
    change Q (x+y) (x+y) = 0
    rw [map_add Q,LinearMap.add_apply,map_add,map_add,hq]
    rw [show Q x x + Q x y + (Q y x + -Q x x) = Q x y + Q y x by abel,hxy]
  · rw [← traceForm_self]
    change Q (x-y) (x-y) = 0
    rw [map_sub Q,LinearMap.sub_apply,map_sub,map_sub,hq]
    rw [show Q x x - Q x y - (Q y x - -Q x x) = -(Q x y + Q y x) by abel,hxy,neg_zero]

end Wall
end Planar.Interior
