module
public import SingleControl.Periodic
public import SingleControl.PeriodicMatching

/-!
# Continuous families and nonlinear observations on the torus

The terminal propagator acts on a moving mean. The matching argument
takes place on the fixed mean fibre in the terminal Sobolev norm.
-/

@[expose] public noncomputable section
namespace SingleControl
open Planar.Approximation


namespace Periodic

open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations (realization)
open ControlFoundations.SobolevObservations (H forget variations)
open ControlFoundations.ForcedEvolution (phase)
open ControlFoundations.ForcedTerminal (observePhase forget_phase difference_mem)
open Planar.FiniteControls (Reach reached_mean energy_data)
open Planar.PeriodicData (Energy)
open Planar.Periodic (V lowerSpace forget_lowerSpace)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1800000

variable {ι : Type} [Fintype ι] {G : ι → C(Torus,Plane)}
  {r m : ℕ} {x : L2} {f : ℝ → L2} {ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

open Planar.Approximation.Periodic
/-- Endpoints on the actual fixed-mean fibre, before applying the
observation map. -/
theorem dense_variations (hle : r ≤ m) (hm : 1 ≤ m) (hν : 0 < ν) (hT : 0 < T)
    (hx : Velocity x) (hf : MemL2Hs (m-1) T f) (hr : ∀ᵐ t ∂τ, IsReal (f t))
    (hG : ∀ i, mean (toL2 (G i)) = 0) (hu : Hypothesis G m ν T x f)
    : DenseFamilies (attainable G ν T x f (base hle x f T)) := by
  let B := base hle x f T
  have he := energy_data hf
  refine dense_of_uniform (variation hle) (dense_variation hle) _ (translate_isometry B)
    (comparison m x f) (before G ν T x f) _ ?_ (uniform_of_approximation hν hx he hr hu)
  intro D hD η hη
  obtain ⟨S,hi,hsol,hc,_⟩ := Planar.Extras.TorusJoint.lemma_A_1_iii hm hν hT hf hr
  obtain ⟨b,hb,hnear⟩ := choose_switch hle hT hf hi hc x hD hη
  obtain ⟨A,_,hA⟩ := Planar.PeriodicData.lemma_3_2_i hm le_rfl hν hb.1.le hb.2 le_rfl hf hr
  let Z : C(Energy,H r) := ⟨fun z => lowerSpace hle (A z).val,
    (lowerSpace hle).continuous.comp (continuous_subtype_val.comp A.continuous)⟩
  have hd := sub_pos.mpr hb.2
  have hZ (z : Energy) (u : ℝ → L2) (h : Solution ν (T-b) z.val (fun t => f (b+t)) u) :
      forget r (Z z) = u (T-b) := (forget_lowerSpace hle _).trans ((hA z).2 u h)
  refine ⟨b,hb,Z,?_,?_⟩
  · intro w hw
    obtain ⟨u,hs,he'⟩ := hsol b T hb.1.le hb.2 le_rfl (family m x f b w)
    have hj := he' (T-b) (right_mem_Icc.mpr hd.le)
    rw [add_sub_cancel] at hj
    have hz : Z (comparison m x f b w) = observePhase hle (S T b (family m x f b w)) := by
      apply Subtype.ext
      exact (hZ (comparison m x f b w) u hs).trans (hj.trans (forget_phase _ _).symm)
    rw [hz]
    exact hnear w hw
  · intro z hz
    obtain ⟨u,hs⟩ := (hA z).1
    have hreach : Reach G ν f 0 T x (forget r (Z z)) := by
      rw [hZ z u hs]
      exact continue_run hb hz hs
    obtain ⟨hv,hmean⟩ := reached_mean hT hx he hr hG hreach
    have hmem : Z z - B ∈ variations r := difference_mem hv (base_velocity hle)
      (by rw [base_value]; exact (constant_mean _ hv hmean).symm)
    let w : variations r := ⟨Z z - B,hmem⟩
    have hw : translate B w = Z z := add_sub_cancel _ _
    exact ⟨w,show Reach G ν f 0 T x (forget r (translate B w)) from hw.symm ▸ hreach,hw⟩



variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Translate the attainable fibre to put the desired terminal velocity
at the origin. This lets the derivative be restricted to variations. -/
theorem dense_difference {X : Type} [NormedAddCommGroup X] {A : Set X}
    (h : DenseFamilies A) (q : X) : DenseFamilies {w | q + w ∈ A} := by
  intro P _ _ V δ hδ
  obtain ⟨U,hU,he⟩ := h P ⟨fun p => q + V p,continuous_const.add V.continuous⟩ _ hδ
  refine ⟨⟨fun p => U p - q,U.continuous.sub continuous_const⟩,?_,?_⟩
  · intro p
    change q + (U p - q) ∈ A
    rw [add_sub_cancel]
    exact hU p
  · intro p
    change ‖U p - q - V p‖ < δ
    rw [sub_sub]
    exact he p

/-- Nonlinear part of Proposition 3.3 on the physical torus. Only the
restriction to the affine fixed-mean fibre needs to be defined near v.
The derivative at v must be onto on zero-mean variations. -/
theorem proposition_3_3_nonlinear (hν : 0 < ν) (hT : 0 < T) (hx : Velocity x)
    (hf : MemL2Hs (max 1 r - 1) T f) (hr : ∀ᵐ t ∂τ, IsReal (f t))
    (hG : ∀ i, mean (toL2 (G i)) = 0) (hu : Hypothesis G (max 1 r) ν T x f)
    (v : V r) (hv : mean (forget r v.val) = mean x + ∫ t in (0:ℝ)..T, mean (f t))
    (F : H r → E) (D : variations r →L[ℝ] E)
    (hc : ∀ᶠ w in 𝓝 (0 : variations r), ContinuousAt (fun z : variations r => F (v.val+z.val)) w)
    (hd : HasFDerivAt (fun z : variations r => F (v.val+z.val)) D 0)
    (hs : Function.Surjective D) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ι → ℝ → ℝ, Planar.FiniteControls.Signals T α ∧
      ∃ u : ℝ → L2, Solution ν T x (Planar.FiniteControls.total f G α) u ∧
        ∃ y : V r, forget r y.val = u T ∧ hsNorm r (u T - forget r v.val) < ε ∧
          F y.val = F v.val := by
  let hle := le_max_right 1 r
  let B := base hle x f T
  let target : variations r := ⟨v.val-B,difference_mem v.property (base_velocity hle)
    (by rw [base_value]; exact (constant_mean _ v.property hv).symm)⟩
  have ha := dense_variations hle (le_max_left 1 r) hν hT hx hf hr hG hu
  obtain ⟨q,hq,hδ,hF⟩ := nonlinear_match (dense_difference ha target) hc hd hs
    (div_pos hε period_pos)
  have hreach : Reach G ν f 0 T x (forget r (B+(target+q).val)) := hq
  have he : B+(target+q).val = v.val + q.val := by
    change B + (v.val - B + q.val) = _
    abel
  rw [he] at hreach
  obtain ⟨α,hα,u,hu,hfinal⟩ := hreach.at_zero
  have hy : Velocity (forget r (v.val+q.val)) := by
    rw [← hfinal]
    exact hu.solenoidal T (right_mem_Icc.mpr hT.le)
  refine ⟨α,hα,u,hu,⟨v.val+q.val,hy⟩,hfinal.symm,?_,?_⟩
  · rw [hfinal,← map_sub,SobolevObservations.hsNorm_eq,add_sub_cancel_left,mul_comm]
    rw [sub_zero] at hδ
    exact (lt_div_iff₀ period_pos).mp hδ
  · simpa only [Submodule.coe_zero,add_zero] using hF


open RealSmoothSobolev (SmoothField)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open PhysicalObservations (representativeField)
open Planar.TorusCriterion (spanFamily)
open Planar.FourierControl (LocallySaturating)

/-- Nonlinear exact observations under the order-one local saturation
criterion, in the normalization of the fixed-mean Euler return. -/
theorem nonlinear_of_saturation {g : ι → SmoothField} (hg : ∀ i, g i ∈ solenoidalFields)
    (hz : ∀ i, physicalMean (g i) = 0) (hl : LocallySaturating (spanFamily g))
    (hν : 0 < ν) (hT : 0 < T) (hx : Velocity x)
    (hf : MemL2Hs (max 1 r - 1) T f) (hr : ∀ᵐ t ∂τ, IsReal (f t))
    (v : V r) (hv : mean (forget r v.val) = mean x + ∫ t in (0:ℝ)..T, mean (f t))
    (F : H r → E) (D : variations r →L[ℝ] E)
    (hc : ∀ᶠ w in 𝓝 (0 : variations r), ContinuousAt (fun z : variations r => F (v.val+z.val)) w)
    (hd : HasFDerivAt (fun z : variations r => F (v.val+z.val)) D 0)
    (hs : Function.Surjective D) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ι → ℝ → ℝ, Planar.FiniteControls.Signals T α ∧
      ∃ u : ℝ → L2, Solution ν T x (Planar.FiniteControls.total f
        (fun i => representativeField (g i)) α) u ∧
        ∃ y : V r, forget r y.val = u T ∧ hsNorm r (u T - forget r v.val) < ε ∧
          F y.val = F v.val := by
  let A : Planar.FixedMean.Data (fun i => representativeField (g i)) ν T f :=
    ⟨hν,hT,energy_data hf,hr,fun i => Planar.FiniteControls.mean_representative (hz i)⟩
  have hu := A.hypothesis_of_physical hx (le_max_left 1 r)
    (Planar.FixedMean.physical_availability A hg hz hl x)
  exact proposition_3_3_nonlinear hν hT hx hf hr A.zero hu v hv F D hc hd hs hε


/-- The explicit profile of §2.3 fulfills the nonlinear observation
conclusion of the saturation theorem with a single real input. -/
theorem nonlinear_profile {W : C(Torus, Plane)} {z : Plane} {a : ℝ} (ha : 0 < a)
    (hi : InjOn toTorus {x : Plane | ActuatorFormula.radius (x-z) ≤ 3*a})
    (hw : Formula W z a)
    (hν : 0 < ν) (hT : 0 < T) (hx : Velocity x)
    (hf : MemL2Hs (max 1 r - 1) T f) (hr : ∀ᵐ t ∂τ, IsReal (f t))
    (v : V r) (hv : mean (forget r v.val) = mean x + ∫ t in (0:ℝ)..T, mean (f t))
    (F : H r → E) (D : variations r →L[ℝ] E)
    (hc : ∀ᶠ w in 𝓝 (0 : variations r), ContinuousAt (fun z : variations r => F (v.val+z.val)) w)
    (hd : HasFDerivAt (fun z : variations r => F (v.val+z.val)) D 0)
    (hs : Function.Surjective D) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo 0 T ∧
      ∃ u : ℝ → L2, StrongSolution ν T r x (fun t => f t + α t • toL2 W) u ∧
        ∃ y : V r, forget r y.val = u T ∧ hsNorm r (u T - forget r v.val) < ε ∧
          F y.val = F v.val := by
  let p := period⁻¹ • z
  have hb := div_pos ha period_pos
  have ho := flat_of_chart ha hi
  have ho' : InjOn toTorus (Planar.Interior.Shifts.disk z (3*a)) :=
    hi.mono fun x hx => ((mem_disk_iff ha z x).mp hx).le
  have hW := (Planar.ContinuousControls.theorem_2_3_physical ha ho').1
  have hsame := hw.unique (formula_of_embedded ha hi hW)
  have hz : physicalMean (ScalarForcing.repeated p hb 0) = 0 :=
    Localized.pair_span_mean p hb _ ((PhysicalActuatorCoefficients.physicalSpan
      (Localized.pair p hb)).add_mem (Submodule.subset_span (mem_range_self 0))
      (Submodule.subset_span (mem_range_self 1)))
  obtain ⟨α,hα,u,hu,hy⟩ := nonlinear_of_saturation
    (g := fun _ : Unit => ScalarForcing.repeated p hb 0)
    (fun _ => ScalarForcing.repeated_solenoidal p hb 0)
    (fun _ => hz) (Planar.ContinuousControls.embedded_saturation hb ho)
    hν hT hx hf hr v hv F D hc hd hs hε
  have he : Planar.FiniteControls.total f
      (fun _ : Unit => representativeField (ScalarForcing.repeated p hb 0)) α =
      (fun t => f t + α () t • toL2 W) := by
    funext t
    rw [hsame]
    simp [Planar.FiniteControls.total,ScalarForcing.field,p]
  rw [he] at hu
  obtain ⟨hα,hk,ht⟩ := hα ()
  have hsm : IsSmooth W := by rw [hsame]; exact hW.smooth
  exact ⟨α (),hα,hk,ht,u,strong_solution hν hT hf hr hsm hα.continuous hu,hy⟩

end Periodic
end SingleControl
