module
public import SingleControl.HigherEulerSharp

/-! Extension from tangent H¹ to divergence-free tangent L², jointly
strongly continuous and invertible with the same sharp gain. -/

@[expose] public noncomputable section
namespace SingleControl.HigherEuler
open Set Filter MeasureTheory Planar.Linearised Planar.Linearised.Wall
open LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open scoped Topology Interval ContDiff InnerProductSpace
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
variable (A : Operators dom V S) (hv : ContDiff ℝ ∞ (Function.uncurry V))
local notation "I" => Time S
open Planar.Interior Planar.Interior.Passage
variable {Y P : Motion Ω} {s t b : Time S} {x : Scalar Ω}
  {g : ℝ → Scalar Ω} {w : Time S → Scalar Ω}
  (hy : ∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (V t))

open Planar Planar.Interior.WallEvolution WallFlow SmoothFlow

open FlowAnalysis.StrongLinearEvolution (continuous_of_dense_bounded continuous_uncurry)
variable {M : ℝ → ℝ}

theorem growth_le (hM : Continuous M) (hn : ∀ t, 0 ≤ M t) (s t : I) :
    growth M s t ≤ Real.exp (∫ r in 0..S, M r) := by
  apply Real.exp_le_exp.mpr
  exact intervalIntegral.integral_mono_interval (le_min s.property.1 t.property.1)
    (min_le_max) (max_le s.property.2 t.property.2) (Eventually.of_forall hn)
    (hM.intervalIntegrable _ _)

def Agrees (F : Kernel S (Solenoidal Ω)) : Prop :=
  ∀ (t s : I) (v : X Ω), F.op t s (energy Ω v) = energy Ω (velocity dom A.flow A.N t s v)

theorem transport {F : Kernel S (Solenoidal Ω)} (he : Agrees A F) : F.Transport := by
  constructor
  · intro t x
    refine congrFun ((Energy.dense_energy dom).equalizer (F.op t t).continuous continuous_id ?_) x
    funext v
    exact (he t t v).trans (congrArg (energy Ω) (velocity_diagonal _ _ _ _ _))
  intro t r s x
  refine congrFun ((Energy.dense_energy dom).equalizer
    ((F.op t r).continuous.comp (F.op r s).continuous) (F.op t s).continuous ?_) x
  funext v
  change F.op t r (F.op r s (energy Ω v)) = F.op t s (energy Ω v)
  rw [he,he,he,velocity_cocycle]

include hv hy in
theorem extend (h : Energy.Path dom Y S)
    (hM : Continuous M) (hn : ∀ t, 0 ≤ M t) (hg : Energy.Majorant dom Y S M) :
    ∃ U : (I × I) → Solenoidal Ω →L[ℝ] Solenoidal Ω,
      (∀ (p : I × I) (v : X Ω), U p (energy Ω v) =
        energy Ω (velocity dom A.flow A.N p.1 p.2 v)) ∧
      ∀ p x, ‖U p x‖ ≤ growth M p.2 p.1 * ‖x‖ := by
  let E := energy Ω
  let D : I × I → X Ω →L[ℝ] Solenoidal Ω :=
    fun p => E.comp (velocity dom A.flow A.N p.1 p.2)
  let U := fun p => (D p).toLinearMap.extendOfNorm E.toLinearMap
  have he (p : I × I) (v : X Ω) : U p (E v) = D p v :=
    LinearMap.extendOfNorm_eq (f := (D p).toLinearMap) (Energy.dense_energy dom)
      ⟨growth M p.2 p.1,velocity_bound A hv hy h hM hn hg p.1 p.2⟩ v
  have hb (p : I × I) (x : Solenoidal Ω) : ‖U p x‖ ≤ growth M p.2 p.1 * ‖x‖ := by
    refine closure_minimal (s := range E.toLinearMap)
      (t := {z : Solenoidal Ω | ‖U p z‖ ≤ growth M p.2 p.1 * ‖z‖}) ?_
      (isClosed_le (U p).continuous.norm (continuous_const.mul continuous_norm))
      (Energy.dense_energy dom x)
    rintro _ ⟨v,rfl⟩
    change ‖U p (E v)‖ ≤ growth M p.2 p.1 * ‖E v‖
    rw [he]
    exact velocity_bound A hv hy h hM hn hg p.1 p.2 v
  exact ⟨U,he,hb⟩

include hv hy in
theorem family (h : Energy.Path dom Y S)
    (hM : Continuous M) (hn : ∀ t, 0 ≤ M t) (hg : Energy.Majorant dom Y S M) :
    ∃ F : Kernel S (Solenoidal Ω), Agrees A F ∧ F.Transport ∧
      ∀ t s x, ‖F.op t s x‖ ≤ growth M s t * ‖x‖ := by
  obtain ⟨U,he,hb⟩ := extend A hv hy h hM hn hg
  let B := Real.exp (∫ r in 0..S, M r)
  have hb' (p : I × I) : ‖U p‖ ≤ B :=
    (U p).opNorm_le_bound (Real.exp_pos _).le fun v =>
      (hb p v).trans (mul_le_mul_of_nonneg_right (growth_le hM hn p.2 p.1) (norm_nonneg _))
  have hc (v : X Ω) : Continuous (fun p => U p (energy Ω v)) := by
    simp only [he]
    have h₁ := velocity_strong dom A.flow A.N
    have h₂ : Continuous (fun p : I × I => (p,v)) := continuous_id.prodMk continuous_const
    have h₃ := h₁.comp h₂
    exact (energy Ω).continuous.comp h₃
  have hu := continuous_uncurry U
    (continuous_of_dense_bounded U (energy Ω).toLinearMap (Energy.dense_energy dom) hc B hb') B hb'
  let F : Kernel S (Solenoidal Ω) := ⟨A.flow.time,fun t s => U (t,s),hu,B,
    (Real.exp_pos _).le,fun t s => hb' (t,s)⟩
  have ha : Agrees A F := fun t s => he (t,s)
  exact ⟨F,ha,transport A ha,fun t s => hb (t,s)⟩

end SingleControl.HigherEuler
