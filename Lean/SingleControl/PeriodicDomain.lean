module

public import SingleControl.PeriodicNonlinear

/-!
# Local nonlinear observations on the physical torus

The admissible directions are precisely the zero-mean velocities in Vʳ.
We restrict the observation to that fibre and choose the error so that
the terminal velocity belongs to its prescribed neighbourhood. Free
evolution up to b transports the mean to the chosen final window.
-/

@[expose] public noncomputable section
namespace SingleControl.Periodic

open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.SobolevObservations (H forget variations regular)
open ControlFoundations.WeakGluing (join join_terminal)
open Planar.Periodic (V)
open scoped Topology ContDiff

attribute [local irreducible] TorusSobolev.HasOrder

variable {r k : ℕ} {ν T b ε : ℝ} {x : L2} {f : ℝ → L2}
  {W : C(Torus, Plane)} {z : Plane} {a : ℝ}

private theorem velocity_closed : IsClosed {v : L2 | Velocity v} := by
  have hr : IsClosed {v : L2 | IsReal v} := by
    have h := RealSobolevReality.isClosed_isReal.preimage (PeriodL2.pullback period_pos).continuous
    simp only [Set.preimage_ofPred_eq, PeriodL2.isReal_pullback_iff] at h
    exact h
  have hs : IsClosed {v : L2 | IsWeaklySolenoidal v} := by
    have h := isClosed_eq ForceProjection.project.continuous continuous_id
    simpa only [id_eq, ForceProjection.project_iff] using h
  exact hr.inter hs

/-- The closure of the smooth variation fields equals the kernel of
the physical mean on the solenoidal Sobolev space. -/
theorem mem_variations_iff {u : H r} :
    u ∈ variations r ↔ u ∈ V r ∧ mean (forget r u) = 0 := by
  have hz : mean (forget r 0) = 0 := by
    rw [map_zero, ← ForcedMean.meanCLM_apply, map_zero]
  constructor
  · intro hu
    have h : u - 0 ∈ variations r := by rwa [sub_zero]
    refine ⟨?_, (SobolevObservations.mean_eq_of_sub_mem h).trans hz⟩
    apply closure_minimal (s := (regular r : Set (H r)))
      (t := (forget r) ⁻¹' {v | Velocity v}) _ (velocity_closed.preimage (forget r).continuous) hu
    intro y hy
    obtain ⟨v,hv,_,rfl⟩ := (SobolevObservations.mem_regular_iff r y).mp hy
    change Velocity (forget r (SobolevObservations.field r v))
    rw [SobolevObservations.forget_field]
    exact Planar.Periodic.physical_velocity hv
  · rintro ⟨hv,hm⟩
    have h := ForcedTerminal.difference_mem (v := u) (w := 0) hv
      (V r).zero_mem (hm.trans hz.symm)
    rwa [sub_zero] at h

/-- The natural inclusion of admissible increments into the velocity space. -/
def variationInclusion (r : ℕ) : variations r →L[ℝ] V r :=
  (variations r).subtypeL.codRestrict (V r) fun u =>
    (mem_variations_iff.mp u.property).1

private theorem fibre_restriction (v : V r) {U : Set (V r)} (hU : U ∈ 𝓝 v)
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

private theorem nonlinear_window (ha : 0 < a)
    (hi : InjOn toTorus {x : Plane | ActuatorFormula.radius (x-z) ≤ 3*a})
    (hw : Formula W z a)
    (hν : 0 < ν) (hb : 0 ≤ b) (hT : b < T) (hx : Velocity x)
    (hf : MemL2Hs (max 1 r - 1) T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (v : V r) (hv : mean (forget r v.val) = mean x + ∫ t in (0:ℝ)..T, mean (f t))
    (F : H r → Fin k → ℝ) (D : variations r →L[ℝ] (Fin k → ℝ))
    (hc : ∀ᶠ w in 𝓝 (0 : variations r), ContinuousAt (fun z : variations r => F (v.val+z.val)) w)
    (hd : HasFDerivAt (fun z : variations r => F (v.val+z.val)) D 0)
    (hs : Function.Surjective D) (hε : 0 < ε) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ u : ℝ → L2, Solution ν T x (fun t => f t + α t • toL2 W) u ∧
        ∃ y : V r, forget r y.val = u T ∧ hsNorm r (u T - forget r v.val) < ε ∧
          F y.val = F v.val := by
  rcases hb.eq_or_lt with h | hb
  · subst b
    obtain ⟨α,hα,hk,ht,u,hu,hy⟩ :=
      nonlinear_profile ha hi hw hν hT hx hf hr v hv F D hc hd hs hε
    exact ⟨α,hα,hk,ht,u,hu.1,hy⟩
  obtain ⟨δ,hδ,rfl⟩ : ∃ δ : ℝ, 0 < δ ∧ T = b + δ :=
    ⟨T-b,sub_pos.mpr hT,(add_sub_cancel _ _).symm⟩
  have hfb : MemL2Hs (max 1 r - 1) b f := by
    simpa only [zero_add] using
      (ForceCost.shift_mem hf (a := 0) (d := b) le_rfl (by simpa using hT.le))
  have hrb : ∀ᵐ t ∂volume.restrict (Icc 0 b), IsReal (f t) :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hT.le) hr
  obtain ⟨u,hu⟩ := Planar.Periodic.energy_existence hν hb hx hfb hrb
  have htail : ∀ᵐ t ∂volume.restrict (Icc 0 δ), IsReal (f (b+t)) := by
    have hμ := Measure.restrict_mono_set (volume : Measure ℝ)
      (show Icc b (b+δ) ⊆ Icc 0 (b+δ) from Icc_subset_Icc_left hb.le)
    exact (ForceCost.translate b δ).quasiMeasurePreserving.ae
      (hr.filter_mono (ae_mono hμ))
  have hmean : mean (forget r v.val) = mean (u b) +
      (∫ t in (0:ℝ)..δ, mean (f (b+t))) := by
    have hint := ForcedMean.integrable_mean hf
    have h₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mpr
      (hint.mono_set (Icc_subset_Icc_right hT.le))
    have h₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      (hint.mono_set (Icc_subset_Icc_left hb.le))
    rw [hv, Planar.Periodic.energy_mean hb hx hfb hrb hu,
      intervalIntegral.integral_comp_add_left (fun t => mean (f t)) b, add_zero,
      add_assoc, intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  obtain ⟨α,hα,hk,ht,U,hU,y,hy,he,hF⟩ :=
    nonlinear_profile ha hi hw hν hδ (hu.solenoidal b (right_mem_Icc.mpr hb.le))
      (ForceCost.shift_mem hf hb.le le_rfl) htail v hmean F D hc hd hs hε
  obtain ⟨β,hβ,hβ',hsup,hjoin⟩ := Planar.Periodic.join_scalar hb hδ hu W hα hk ht hU.1
  refine ⟨β,hβ,hβ',hsup,join b u U,hjoin,y,?_,?_,hF⟩
  · rw [join_terminal b δ hδ,hy]
  · rw [join_terminal b δ hδ]
    exact he

/-- The local nonlinear version of Theorem 2.3 in a prescribed final interval.
Only increments of zero mean need to give all observation directions.
The observation has no regularity requirement outside its neighbourhood. -/
theorem nonlinear_local_profile (ha : 0 < a)
    (hi : InjOn toTorus {x : Plane | ActuatorFormula.radius (x-z) ≤ 3*a})
    (hw : Formula W z a)
    (hν : 0 < ν) (hb : 0 ≤ b) (hT : b < T) (hε : 0 < ε) (_hk : 1 ≤ k)
    (hx : Velocity x) (hf : MemL2Hs (max 1 r - 1) T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (v : V r) (hv : mean (forget r v.val) = mean x + ∫ t in (0:ℝ)..T, mean (f t))
    {U : Set (V r)} (hU : U ∈ 𝓝 v) (G : V r → Fin k → ℝ) (hG : ContDiffOn ℝ 1 G U)
    (hs : ∀ y : Fin k → ℝ, ∃ w : V r, mean (forget r w.val) = 0 ∧ fderiv ℝ G v w = y) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ u : ℝ → L2, StrongSolution ν T r x (fun t => f t + α t • toL2 W) u ∧
        (∀ t ∈ Icc 0 T, mean (u t) = mean x + ∫ s in (0:ℝ)..t, mean (f s)) ∧
        ∃ y : V r, forget r y.val = u T ∧ y ∈ U ∧ hsNorm r (u T - forget r v.val) < ε ∧
          G y = G v := by
  obtain ⟨F,D,hagree,hc,hd,honto⟩ := fibre_restriction v hU G hG hs
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨α,hα,hk,ht,u,hu,y,hy,he,hF⟩ := nonlinear_window ha hi hw hν hb hT hx hf hr v hv
    F D hc hd honto (lt_min hε (mul_pos period_pos hδ))
  have hW := (fixed_profile ha hi hw).1
  have hm : mean (toL2 W) = 0 := by
    funext i
    rw [Momentum.mean_toL2,hW.mean_zero]
    fin_cases i <;> simp [component]
  refine ⟨α,hα,hk,ht,u,strong_solution hν (hb.trans_lt hT) hf hr hW.smooth hα.continuous hu,
    controlled_mean hx hf hr hm hu,y,hy,hsub ?_,(lt_min_iff.mp he).1,?_⟩
  · have hclose := (lt_min_iff.mp he).2
    rw [← hy,← map_sub,SobolevObservations.hsNorm_eq] at hclose
    rw [Metric.mem_ball,dist_eq_norm]
    exact (mul_lt_mul_iff_right₀ period_pos).mp hclose
  · exact (hagree y).symm.trans (hF.trans (hagree v))

end SingleControl.Periodic
