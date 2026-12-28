module

public import SingleControl.PulseModeLimit
import Mathlib.Tactic.Abel

/-!
# Closing the nonlinear equation with cumulative impulse errors

Only convergence of the integrated impulse on each fixed mode at each
fixed time is needed. The limit is a continuous velocity solving the
integrated weak equation in all test directions.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 850000

variable {Ω Γ : Set Plane} {K T E M : ℝ} {x : H Ω}

theorem integrated_add (dom : Domain Ω Γ) (m : DirichletModes Ω)
    (l : VelocityInterpolation Ω K) (ν : ℝ) (w : V Ω T)
    (F D : Load Ω T) (hw : ∀ᵐ r ∂time T, ‖val Ω (w r)‖ ≤ E)
    (i : m.ι) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ r in (0:ℝ)..t, rhs l ν w (F+D) r (dom.modeJet m i)) =
    (∫ r in (0:ℝ)..t, rhs l ν w F r (dom.modeJet m i)) +
      (∫ r in (0:ℝ)..t, D r (dom.modeJet m i)) := by
  obtain ⟨L,hL⟩ := load_integral ht (dom.modeJet m i)
  have he := map_add L F D
  simp only [hL] at he
  rw [mode_split dom m l ν (F+D) w hw i ht,mode_split dom m l ν F w hw i ht,add_assoc]
  exact congrArg (_ + ·) he

private theorem close_modes (dom : Domain Ω Γ) (m : DirichletModes Ω)
    (l : VelocityInterpolation Ω K) (ν : ℝ) (hT : 0 ≤ T) (hx : x ∈ Solenoidal Ω)
    (w : V Ω T) (F : Load Ω T) (hw : ∀ᵐ r ∂time T, ‖val Ω (w r)‖ ≤ E)
    (hm : ∀ i : m.ι, ∀ᵐ t ∂time T, ⟪(m.velocity i).val,val Ω (w t)⟫_ℝ =
      dom.coeff m x (rhs l ν w F) i t) :
    ∃ U, Path l ν x w F U := by
  have hμ : MemLp (rhs l ν w F) 2 (time T) := by
    apply MemLp.add _ (Lp.memLp F)
    exact velocityRHS_memLp l ν (Lp.memLp w) MemLp.zero hw
  obtain ⟨U,hu,hi,ht,ha',hmode',_⟩ :=
    dom.continuous_velocity m x hx w _ hμ (Lp.memLp w) hT hm
  exact ⟨U,hu,hi,ht,ha',fun t ht' => dom.integrated_all_tests m x U _ ht' hμ (hmode' t ht')⟩

theorem passage (dom : Domain Ω Γ) (m : DirichletModes Ω)
    (l : VelocityInterpolation Ω K) (ν : ℝ) (hT : 0 ≤ T) (hx : x ∈ Solenoidal Ω)
    (u : ℕ → V Ω T) (w : V Ω T) (F : ℕ → Load Ω T) (A D : Load Ω T)
    (he : ∀ n, ∀ᵐ r ∂time T, ‖val Ω (u n r)‖ ≤ E)
    (hb : ∀ n, ‖(curl Ω).compLpL 2 (time T) (u n)‖ ≤ M)
    (hv : Tendsto (fun n => (val Ω).compLpL 2 (time T) (u n)) atTop
      (𝓝 ((val Ω).compLpL 2 (time T) w)))
    (hg : ∀ L : V Ω T →L[ℝ] ℝ, Tendsto (fun n => L (u n)) atTop (𝓝 (L w)))
    (hd : ∀ L : Load Ω T →L[ℝ] ℝ, Tendsto (fun n => L (F n)) atTop (𝓝 (L A)))
    (J : ℕ → m.ι → ℝ → ℝ)
    (hj : ∀ i, ∀ t ∈ Icc 0 T, Tendsto (fun n => J n i t) atTop
      (𝓝 (∫ r in (0:ℝ)..t, D r (dom.modeJet m i))))
    (hm : ∀ n i, ∀ᵐ t ∂time T, ⟪(m.velocity i).val,val Ω (u n t)⟫_ℝ =
      dom.coeff m x (rhs l ν (u n) (F n)) i t + J n i t) :
    ∃ U, Path l ν x w (A+D) U := by
  obtain ⟨σ,hσ,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hc : ∀ᵐ r ∂time T, Tendsto (fun n => val Ω (u (σ n) r)) atTop (𝓝 (val Ω (w r))) := by
    filter_upwards [ha,ae_all_iff.mpr (fun n => (val Ω).coeFn_compLpL (u n)),
      (val Ω).coeFn_compLpL w] with r hr h₁ h₂
    simpa only [h₁,h₂] using hr
  have hw : ∀ᵐ r ∂time T, ‖val Ω (w r)‖ ≤ E := by
    filter_upwards [hc,ae_all_iff.mpr he] with r hr hr'
    exact le_of_tendsto hr.norm (Eventually.of_forall (fun n => hr' (σ n)))
  have hmode (i : m.ι) : ∀ᵐ t ∂time T, ⟪(m.velocity i).val,val Ω (w t)⟫_ℝ =
      dom.coeff m x (rhs l ν w (A+D)) i t := by
    filter_upwards [hc,ae_restrict_mem measurableSet_Icc,
      ae_all_iff.mpr (fun n => hm n i)] with t htc ht hm'
    have h' := mode_passage dom m l ν (u ∘ σ) w (F ∘ σ) A
      (fun n => he (σ n)) hw (fun n => hb (σ n)) (hv.comp hσ.tendsto_atTop)
      (fun L => (hg L).comp hσ.tendsto_atTop) (fun L => (hd L).comp hσ.tendsto_atTop) i ht
    have hU : (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    have hJ := ((hj i t ht).comp hσ.tendsto_atTop).mono_left hU
    have hleft := (tendsto_const_nhds (x := (m.velocity i).val)).inner (𝕜 := ℝ) htc
    unfold Domain.coeff
    rw [integrated_add dom m _ _ _ _ _ hw i ht]
    apply tendsto_nhds_unique_of_eventuallyEq (hleft.mono_left hU) ((h'.add hJ).const_add _)
    filter_upwards with n
    simpa only [Domain.coeff,Function.comp_apply,add_assoc] using hm' (σ n)
  exact close_modes dom m l ν hT hx w (A+D) hw hmode

end SingleControl.Pulse.Cartesian
