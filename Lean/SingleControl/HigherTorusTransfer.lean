module
public import Planar.Linearised.Restart
public import FlowAnalysis.StrongLinearEvolution

/-! A dense vector space of two-sided trajectories determines a
jointly strongly continuous propagator on the completion. -/

@[expose] public noncomputable section
namespace SingleControl.HigherTorus
open Planar.Linearised Set Filter MeasureTheory
open scoped Interval Topology
variable {S : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "I" => Time S
variable {U : Kernel S E} {N : Perturbation S E} {g : ℝ → E} {x : E} {s t : Time S}
open FlowAnalysis.StrongLinearEvolution (continuousAt_of_dense continuous_uncurry)
variable {D : Type*} [AddCommGroup D] [Module ℝ D]
  (R : Time S → D →ₗ[ℝ] E) (f : Time S → Time S → ℝ) {B : ℝ}

omit [CompleteSpace E] in
theorem orbit_continuous (hc : ∀ y : D, Continuous (fun t => R t y))
    (V : I × I → E →L[ℝ] E) (hb : ∀ p, ‖V p‖ ≤ B)
    (he : ∀ p y, V p (R p.2 y) = R p.1 y) (p : I × I) (y : D) :
    ContinuousAt (fun q => V q (R p.2 y)) p := by
  have h₁ := ((hc y).comp continuous_fst).continuousAt (x := p)
  have h₂ := ((hc y).comp continuous_snd).continuousAt (x := p)
  have h₃ : Tendsto (fun q => B * dist (R p.2 y) (R q.2 y) + dist (R q.1 y) (R p.1 y))
      (𝓝 p) (𝓝 0) := by
    simpa only [Function.comp_def,dist_self,mul_zero,add_zero] using
      (((tendsto_const_nhds (x := R p.2 y)).dist h₂.tendsto).const_mul B).add (h₁.tendsto.dist (tendsto_const_nhds (x := R p.1 y)))
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_ h₃
  intro q
  exact (dist_triangle _ (V q (R q.2 y)) _).trans (add_le_add
    (((V q).dist_le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hb q) dist_nonneg))
    (by rw [he,he]))

theorem complete_family (hS : 0 ≤ S)
    (hd : ∀ t, DenseRange (R t)) (hc : ∀ y : D, Continuous (fun t => R t y))
    (hf : ∀ t s, 0 ≤ f t s) (hb : ∀ t s, f t s ≤ B)
    (he : ∀ t s y, ‖R t y‖ ≤ f t s * ‖R s y‖) :
    ∃ U : Kernel S E, U.Transport ∧ (∀ t s y, U.op t s (R s y) = R t y) ∧
      ∀ t s x, ‖U.op t s x‖ ≤ f t s * ‖x‖ := by
  let V := fun p : I × I => (R p.1).extendOfNorm (R p.2)
  have ha (p : I × I) (y : D) : V p (R p.2 y) = R p.1 y :=
    LinearMap.extendOfNorm_eq (f := R p.1) (hd p.2) ⟨f p.1 p.2,he p.1 p.2⟩ y
  have hh (p : I × I) (x : E) : ‖V p x‖ ≤ f p.1 p.2 * ‖x‖ := by
    refine closure_minimal (s := range (R p.2))
      (t := {x : E | ‖V p x‖ ≤ f p.1 p.2 * ‖x‖}) ?_
      (isClosed_le (V p).continuous.norm (continuous_const.mul continuous_norm)) (hd p.2 x)
    rintro _ ⟨y,rfl⟩
    change ‖V p (R p.2 y)‖ ≤ f p.1 p.2 * ‖R p.2 y‖
    rw [ha]
    exact he _ _ _
  let a : I := ⟨0,left_mem_Icc.mpr hS⟩
  have hB := (hf a a).trans (hb a a)
  have hm (p : I × I) : ‖V p‖ ≤ B :=
    (V p).opNorm_le_bound hB fun x =>
      (hh p x).trans (mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg x))
  have hv (x : E) : Continuous (fun p => V p x) :=
    continuous_iff_continuousAt.mpr fun p => continuousAt_of_dense V (R p.2) (hd p.2) p
      (orbit_continuous R hc V hm ha p) B (Eventually.of_forall hm) x
  let U : Kernel S E := ⟨hS,fun t s => V (t,s),continuous_uncurry V hv B hm,
    B,hB,fun t s => hm (t,s)⟩
  refine ⟨U,?_,fun t s => ha (t,s),fun t s => hh (t,s)⟩
  constructor
  · intro t x
    refine congrFun ((hd t).equalizer (V (t,t)).continuous continuous_id ?_) x
    exact funext (ha (t,t))
  intro t r s x
  refine congrFun ((hd s).equalizer ((V (t,r)).continuous.comp (V (r,s)).continuous)
    (V (t,s)).continuous ?_) x
  funext y
  change V (t,r) (V (r,s) (R s y)) = V (t,s) (R s y)
  rw [ha (r,s),ha (t,r),ha (t,s)]

end SingleControl.HigherTorus
