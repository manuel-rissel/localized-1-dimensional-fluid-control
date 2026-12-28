module

public import SingleControl.PulseFinal
public import SingleControl.PulseConvergence
import Mathlib.Tactic.Linarith

/-!
# Strong convergence at the terminal time

For a common force on a final free interval, strong time L² convergence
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

theorem terminal_map (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (f : Lp (H Ω) 2 (time T)) (hb : 0 < b) (hT : b < T) :
    ∃ S : ℝ → Solenoidal Ω → X Ω, ∀ s ∈ Ioo b T, Continuous (S s) ∧
      ∀ (u : V Ω T) (U : ℝ → H Ω) (q : FinalBalance l b f u U) (hs : s ∈ Icc b T),
        val Ω (S s ⟨U s,q.tangent _ hs⟩) = U T := by
  have he := dom.strong_evolution zero_lt_one
  have h₁ := sub_pos.mpr hT
  have h₂ := sub_lt_self T hb
  have hf := Lp.memLp f
  obtain ⟨S,hS⟩ := dom.terminal_values zero_lt_one he h₂ hf
  have hc := Free.stability_of_curl dom zero_lt_one h₂ hf
    (Free.half_curl dom zero_lt_one he h₂ hf hS)
    (Free.short_curl dom zero_lt_one he h₁ h₂ hf hS)
  refine ⟨fun s => S (T-s),?_⟩
  intro s hs
  have hd : T-s ∈ Ioo 0 (T-b) := ⟨sub_pos.mpr hs.2,sub_lt_sub_left hs.1 _⟩
  refine ⟨hc.continuous dom.curl_bijective hd,?_⟩
  intro u U q hs'
  obtain ⟨a,ha,_⟩ := q.restart dom hb.le hs'
  have h := hS (T-s) hd ⟨U s,q.tangent _ hs'⟩
  rw [sub_sub_cancel] at h
  simpa only [ha,add_sub_cancel] using h a

theorem terminal_convergence (dom : Domain Ω Γ) (hb : 0 < b) (hT : b < T)
    {u : ℕ → V Ω T} {w : V Ω T} {U : ℕ → ℝ → H Ω} {W : ℝ → H Ω}
    (a : ∀ n, FinalBalance l b f (u n) (U n)) (z : FinalBalance l b f w W)
    (hv : Tendsto (fun n => (val Ω).compLpL 2 (time T) (u n)) atTop
      (𝓝 ((val Ω).compLpL 2 (time T) w))) :
    val Ω (strongValue Ω (W T)) = W T ∧
    (∀ n, val Ω (strongValue Ω (U n T)) = U n T) ∧
    Tendsto (fun n => strongValue Ω (U n T)) atTop (𝓝 (strongValue Ω (W T))) := by
  obtain ⟨S,hS⟩ := terminal_map dom l f hb hT
  have hval (v : V Ω T) (V : ℝ → H Ω) (q : FinalBalance l b f v V) :
      val Ω (strongValue Ω (V T)) = V T := by
    obtain ⟨s,hs⟩ := nonempty_Ioo.mpr hT
    exact val_strongValue ⟨_,(hS s hs).2 v V q (Ioo_subset_Icc_self hs)⟩
  refine ⟨hval _ _ z,fun n => hval _ _ (a n),by_subsequences ?_⟩
  intro φ hφ
  obtain ⟨σ,_,ha⟩ := (tendstoInMeasure_of_tendsto_Lp (hv.comp hφ)).exists_seq_tendsto_ae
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
  have hh (v : V Ω T) (V : ℝ → H Ω) (q : FinalBalance l b f v V) :
      strongValue Ω (V T) = S s ⟨V s,q.tangent s hs'⟩ :=
    val_injective dom.isOpen ((hval _ _ q).trans ((hS s hs).2 v V q hs').symm)
  refine ⟨σ,?_⟩
  simp only [hh _ _ z,fun n => hh _ _ (a n)]
  exact ((hS _ hs).1.tendsto _).comp (tendsto_subtype_rng.mpr hlim)

end SingleControl.Pulse.Cartesian
