module
public import SingleControl.EnergyTorusControl
public import SingleControl.PeriodicDomain

/-! # Finite families of periodic forces and local terminal observations

The derivative is tested on mean-zero variations in the physical velocity
space. The error in the physical Sobolev norm also keeps the endpoint
in the specified domain of the observation.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.SobolevObservations (H forget variations)
open Planar.FiniteControls (Signals total)
open Planar.Periodic (V)
open Planar.TorusCriterion (spanFamily)
open Planar.FourierControl (LocallySaturating)
open SingleControl.Periodic (variationInclusion mem_variations_iff)
open RealSmoothSobolev (SmoothField)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open PhysicalObservations (representativeField)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

variable {ι : Type} [Fintype ι] {r k m : ℕ} {g : ι → SmoothField} {kind : Energy.Forcing}

/-- The periodic control conclusion of Theorem 4.2, with independent scalar
coefficients and arbitrary local C¹ observations of positive finite dimension. -/
def FamilyControls (P : ι → C(Torus, Registry.Plane)) : Prop :=
  ∀ ν T ε : ℝ, 0 < ν → 0 < T → 0 < ε → ∀ r k : ℕ, 1 ≤ k →
  ∀ f : ℝ → L2, MemL2Hs (max 1 r - 1) T f →
  (∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) →
  ∀ x : L2, Velocity x → ∀ v : V r,
  mean (forget r v.val) = mean x + (∫ t in (0:ℝ)..T, mean (f t)) →
  ∀ U ∈ 𝓝 v, ∀ G : V r → Fin k → ℝ, ContDiffOn ℝ 1 G U →
  (∀ y : Fin k → ℝ, ∃ w : V r, mean (forget r w.val) = 0 ∧ fderiv ℝ G v w = y) →
  ∃ α : ι → ℝ → ℝ, Signals T α ∧
    ∃ u : ℝ → L2, Solution ν T x (total f P α) u ∧
      ∃ y : V r, forget r y.val = u T ∧ y ∈ U ∧
        hsNorm r (u T - forget r v.val) < ε ∧ G y = G v

/-- Restrict the observation to the affine space through the target. -/
theorem fibre_restriction (v : V r) {U : Set (V r)} (hU : U ∈ 𝓝 v)
    (G : V r → Fin k → ℝ) (hG : ContDiffOn ℝ 1 G U)
    (hs : ∀ y : Fin k → ℝ, ∃ w : V r, mean (forget r w.val) = 0 ∧ fderiv ℝ G v w = y) :
    ∃ (F : H r → Fin k → ℝ) (D : variations r →L[ℝ] (Fin k → ℝ)),
      (∀ w : V r, F w.val = G w) ∧
      (∀ᶠ w in 𝓝 (0 : variations r), ContinuousAt (fun z : variations r => F (v.val+z.val)) w) ∧
      HasFDerivAt (fun z : variations r => F (v.val+z.val)) D 0 ∧ Function.Surjective D := by
  obtain ⟨F,hF⟩ := (show Function.Injective (Subtype.val : V r → H r) from
    Subtype.val_injective).surjective_comp_right G
  have hagree (w : V r) : F w.val = G w := congrFun hF w
  let i := variationInclusion r
  let p (w : variations r) := v + i w
  have hp : Continuous p := continuous_const.add i.continuous
  have hp0 : p 0 = v := by
    change v + i 0 = v
    exact (congrArg (v + ·) i.map_zero).trans (add_zero v)
  have he : (fun w : variations r => F (v.val+w.val)) = G ∘ p :=
    funext fun w => hagree (p w)
  refine ⟨F,(fderiv ℝ G v).comp i,hagree,?_,?_,?_⟩
  · rw [he]
    have h : Tendsto p (𝓝 0) (𝓝 v) := by
      rw [← hp0]
      exact hp.continuousAt
    filter_upwards [h.eventually (eventually_mem_nhds_iff.mpr hU)] with w hw
    exact (hG.contDiffAt hw).continuousAt.comp hp.continuousAt
  · rw [he]
    have hd : HasFDerivAt G (fderiv ℝ G v) (p 0) := by
      rw [hp0]
      exact (hG.contDiffAt hU).differentiableAt_one.hasFDerivAt
    have hp' : HasFDerivAt p i 0 := i.hasFDerivAt.const_add v
    exact hd.comp 0 hp'
  · intro y
    obtain ⟨w,hm,hw⟩ := hs y
    exact ⟨⟨w.val,mem_variations_iff.mpr ⟨w.property,hm⟩⟩,hw⟩

/-- Any of the four return spaces may witness local saturation. -/
theorem family_controls (hm : m ≤ 1) (hg : ∀ i, g i ∈ solenoidalFields)
    (hz : ∀ i, physicalMean (g i) = 0)
    (hl : Energy.Torus.Local m (Energy.Torus.space m kind (spanFamily g))) :
    FamilyControls (fun i => representativeField (g i)) := by
  intro ν T ε hν hT hε r k _ f hf hr x hx v hv U hU G hG hs
  obtain ⟨F,D,hagree,hc,hd,honto⟩ := fibre_restriction v hU G hG hs
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨α,hα,u,hu,y,hy,he,hF⟩ :=
    Energy.Torus.control_nonlinear hm hg hz hl hν hT hx hf hr v hv F D hc hd honto
      (lt_min hε (mul_pos period_pos hδ))
  refine ⟨α,hα,u,hu,y,hy,hsub ?_,(lt_min_iff.mp he).1,?_⟩
  · have hclose := (lt_min_iff.mp he).2
    rw [← hy,← map_sub,SobolevObservations.hsNorm_eq] at hclose
    rw [Metric.mem_ball,dist_eq_norm]
    exact (mul_lt_mul_iff_right₀ period_pos).mp hclose
  · exact (hagree y).symm.trans (hF.trans (hagree v))

/-- The S₁ᶜ test for a family of profiles in Definition 4.1. -/
theorem family_controls_of_saturation (hg : ∀ i, g i ∈ solenoidalFields)
    (hz : ∀ i, physicalMean (g i) = 0) (hl : LocallySaturating (spanFamily g)) :
    FamilyControls (fun i => representativeField (g i)) := by
  apply family_controls (kind := .constant) le_rfl hg hz
  rw [Energy.Torus.constant_one]
  exact hl

end SingleControl.Theorems
