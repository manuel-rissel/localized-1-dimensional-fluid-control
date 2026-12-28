module

public import SingleControl.PulseTerminal
public import SingleControl.ResetEvolutionContinuity
import Mathlib.Tactic.Linarith

/-!
# Strong convergence at the terminal time

For convergent body forces on the terminal interval, strong time L² convergence
of velocities implies norm convergence of their terminal jets. The
observation time inside the free interval can depend on the subsequence.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough

set_option maxHeartbeats 1200000

variable {Ω Γ : Set Plane} {K T b : ℝ} {l : VelocityInterpolation Ω K}
  {f : Lp (H Ω) 2 (time T)}

theorem variable_terminal_map (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hb : 0 < b) {s : ℝ} (hs : s ∈ Ioo b T) :
    ∃ S : C(Reset.Data Ω T, X Ω),
      ∀ (f : Reset.Drive Ω T) (u : V Ω T) (U : ℝ → H Ω) (q : FinalBalance l b f u U)
        (hs : s ∈ Icc b T),
        val Ω (S (⟨U s,q.tangent _ hs⟩,f)) = U T := by
  have h := (hb.trans hs.1).le
  have hδ := sub_pos.mpr hs.2
  obtain ⟨S,hS⟩ := Reset.shifted_continuous dom zero_lt_one hδ (T := T) h
    (le_refl 0) (by linarith)
  simp only [zero_add] at hS
  refine ⟨⟨fun p => reconstruction dom.curl_bijective (S p),
    (reconstruction dom.curl_bijective).continuous.comp S.continuous⟩,?_⟩
  intro f u U q hs'
  obtain ⟨a,ha,_⟩ := q.restart dom hb.le hs'
  obtain ⟨p,v,hv,hv'⟩ := hS (⟨U s,q.tangent _ hs'⟩,f)
  have hf : MemLp (fun r => f (s+r)) 2 (time (T-s)) :=
    ((Lp.memLp f).mono_measure (Measure.restrict_mono_set _
      (Icc_subset_Icc_left h))).comp_measurePreserving (EnergyVelocity.restart_measure s T)
  have he : p.U (T-s) = a.U (T-s) := (p.unique a dom zero_lt_one hf).1 (right_mem_Icc.mpr hδ.le)
  change val Ω (reconstruction _ (S _)) = _
  rw [← hv',reconstruction_curl,hv,he,ha]
  exact congrArg U (add_sub_cancel _ _)

theorem variable_terminal_convergence (dom : Domain Ω Γ) (hb : 0 < b) (hT : b < T)
    {u : ℕ → V Ω T} {w : V Ω T} {U : ℕ → ℝ → H Ω} {W : ℝ → H Ω}
    {f' : ℕ → Lp (H Ω) 2 (time T)} (hf : Tendsto f' atTop (𝓝 f))
    (a : ∀ n, FinalBalance l b (f' n) (u n) (U n)) (z : FinalBalance l b f w W)
    (hv : Tendsto (fun n => (val Ω).compLpL 2 (time T) (u n)) atTop
      (𝓝 ((val Ω).compLpL 2 (time T) w))) :
    val Ω (strongValue Ω (W T)) = W T ∧
    (∀ n, val Ω (strongValue Ω (U n T)) = U n T) ∧
    Tendsto (fun n => strongValue Ω (U n T)) atTop (𝓝 (strongValue Ω (W T))) := by
  have hval {g : Reset.Drive Ω T} (v : V Ω T) (V : ℝ → H Ω) (q : FinalBalance l b g v V) :
      val Ω (strongValue Ω (V T)) = V T := by
    obtain ⟨s,hs⟩ := nonempty_Ioo.mpr hT
    obtain ⟨S,hS⟩ := variable_terminal_map dom l hb hs
    exact val_strongValue ⟨_,hS g v V q (Ioo_subset_Icc_self hs)⟩
  refine ⟨hval _ _ z,fun n => hval _ _ (a n),by_subsequences ?_⟩
  intro φ hφ
  obtain ⟨σ,hσ,ha⟩ := (tendstoInMeasure_of_tendsto_Lp (hv.comp hφ)).exists_seq_tendsto_ae
  have he : ∀ᵐ t ∂time T, Tendsto (fun n => U (φ (σ n)) t) atTop (𝓝 (W t)) := by
    filter_upwards [ha,z.agrees,(val Ω).coeFn_compLpL w,
      ae_all_iff.mpr (fun n => (a n).agrees),
      ae_all_iff.mpr (fun n => (val Ω).coeFn_compLpL (u n))] with t ht h₁ h₂ h₃ h₄
    simpa only [Function.comp_apply,h₁,h₂,h₃,h₄] using ht
  have : (ae (volume.restrict (Ioo b T))).NeBot := by
    rw [ae_neBot,Ne,Measure.restrict_eq_zero,Real.volume_Ioo]
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hT)
  have hsub : Ioo b T ⊆ Icc 0 T :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hb.le)
  obtain ⟨s,hs,hlim⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    (ae_restrict_of_ae_restrict_of_subset hsub he)).exists
  have hs' := Ioo_subset_Icc_self hs
  obtain ⟨S,hS⟩ := variable_terminal_map dom l hb hs
  have hh {g : Reset.Drive Ω T} (v : V Ω T) (V : ℝ → H Ω) (q : FinalBalance l b g v V) :
      strongValue Ω (V T) = S (⟨V s,q.tangent s hs'⟩,g) :=
    val_injective dom.isOpen ((hval _ _ q).trans (hS g v V q hs').symm)
  refine ⟨σ,?_⟩
  simp only [hh _ _ z,fun n => hh _ _ (a n)]
  exact (S.continuous.tendsto _).comp ((tendsto_subtype_rng.mpr hlim).prodMk_nhds
    ((hf.comp hφ).comp hσ.tendsto_atTop))

end SingleControl.Pulse.Cartesian
