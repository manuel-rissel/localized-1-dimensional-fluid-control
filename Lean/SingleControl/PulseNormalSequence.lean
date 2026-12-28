module
public import SingleControl.PulseNormalLift
public import SingleControl.PulseNormalAmplitude
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! # Scalar background approximations and zero profiles -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral.NormalProfile
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.WallData (Wall)
open SingleControl.Cone.Rough (time)
open SingleControl.ImpulseGeneral.ExtensionBounds (JetSpace jet jet_path)
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open scoped ContDiff Topology ENNReal

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Wall dom}
  {T b M : ℝ} {q a : ℝ → ℝ} {f : ℝ → ℝ → ℝ}

/-- The projection preserves a cellwise variation estimate without
differentiating a time-dependent coefficient. -/
theorem amplitude_variation (hp : Function.Periodic q c.L)
    (hs : ContDiff ℝ ∞ (Function.uncurry f)) (hf : ∀ t r, f t r = a t * q r)
    {J : Set ℝ} (hv : BoundedVariationOn (jet c hs) J) :
    BoundedVariationOn (amplitude q a) J ∧
    (eVariationOn (amplitude q a) J).toReal ≤
      ‖projection c q‖ * (eVariationOn (jet c hs) J).toReal := by
  have he : amplitude q a = (projection c q) ∘ jet c hs :=
    funext fun t => (project hp hs hf t).symm
  rw [he]
  have hl := (projection c q).lipschitzWith
  refine ⟨hl.comp_boundedVariationOn hv,?_⟩
  have hm := hl.lipschitzOnWith.comp_eVariationOn_le
    (mapsTo_univ (jet c hs) J)
  have H := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hv) hm
  rwa [ENNReal.toReal_mul,ENNReal.coe_toReal] at H

theorem signal_zero (c : Wall dom) (hs : ContDiff ℝ ∞ (Function.uncurry f)) (T : ℝ) :
    signal c 0 hs T = 0 := by
  have he : projection c 0 = 0 := by simp [projection]
  rw [signal,he]
  exact Lp.ext (((0 : JetSpace c.L →L[ℝ] ℝ).coeFn_compLpL (jet_path c hs T)).trans
    (Lp.coeFn_zero ℝ 2 _).symm)

theorem sample (hq : q ≠ 0) (hp : Function.Periodic q c.L)
    (hs : ContDiff ℝ ∞ (Function.uncurry f)) (hf : ∀ t r, f t r = a t * q r)
    (T : ℝ) : ⇑(signal c q hs T) =ᵐ[time T] a := by
  rw [← amplitude_of_ne hq a]
  exact signal_ae hp hs hf T

theorem scalar_strong {w : ℕ → ℝ → ℝ → ℝ} {u : ℕ → ℝ → ℝ}
    (hq : q ≠ 0) (hp : Function.Periodic q c.L)
    (hw : ∀ n, ContDiff ℝ ∞ (Function.uncurry (w n)))
    (hu : ∀ n t r, w n t r = u n t * q r)
    (hs : ContDiff ℝ ∞ (Function.uncurry f)) (hf : ∀ t r, f t r = a t * q r)
    (h : Tendsto (fun n => jet_path c (hw n) T) atTop (𝓝 (jet_path c hs T)))
    (hm : ∀ n, ∀ t ∈ Icc 0 T, ‖jet c (hw n) t‖ ≤ M) :
    (∀ n, ⇑(signal c q (hw n) T) =ᵐ[time T] u n) ∧
    ⇑(signal c q hs T) =ᵐ[time T] a ∧
    Tendsto (fun n => signal c q (hw n) T) atTop (𝓝 (signal c q hs T)) ∧
    ∀ n, ∀ t ∈ Icc 0 T, |u n t| ≤ ‖projection c q‖ * M := by
  refine ⟨fun n => sample hq hp (hw n) (hu n) T,sample hq hp hs hf T,
    signal_tendsto q hw hs h,fun n t ht => ?_⟩
  simpa only [amplitude_of_ne hq] using amplitude_bound hp (hw n) (hu n) (hm n t ht)

section Physical

variable {A E : Set Plane} {L δ : ℝ} {fr : Frame L}
    {dom : Domain (interior A) Γ} {c : Wall dom} {v : H1 (interior A)}
    {s : Switched.Stream}

theorem select (tube : Tube fr A E δ) (dom : Domain (interior A) Γ)
    (hq : ContDiff ℝ ∞ q) (hp : Function.Periodic q L) (h₀ : (∫ x in (0:ℝ)..L, q x) = 0) :
    ∃ s v, Lift dom fr q s v ∧ (q = 0 → s = zero ∧ v = 0) := by
  by_cases h : q = 0
  · subst q
    exact ⟨zero,0,zero_lift dom fr,fun _ => ⟨rfl,rfl⟩⟩
  obtain ⟨s,v,hl⟩ := exists_lift tube dom hq hp h₀
  exact ⟨s,v,hl,fun he => (h he).elim⟩

theorem Lift.trace_amplitude (d : Lift dom fr q s v) (tube : Tube fr A E δ)
    (hf : ∀ t r, f t r = a t * q r) (t r : ℝ) :
    AppendixWall.normalSignal dom s (amplitude q a) t (fr.point r) = f t r := by
  rw [d.normal tube,amplitude_product,hf]

theorem Lift.uniform_of_traces (d : Lift dom fr q s v)
    {w : ℕ → ℝ → ℝ → ℝ} {u : ℕ → ℝ → ℝ}
    (hp : Function.Periodic q c.L)
    (hw : ∀ n, ContDiff ℝ ∞ (Function.uncurry (w n)))
    (hu : ∀ n t r, w n t r = u n t * q r)
    (hm : ∀ n, ∀ t ∈ Icc 0 T, ‖jet c (hw n) t‖ ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B : ℝ, K ≤ B →
      (∀ᵐ x ∂volume.restrict (interior A), ‖v.val 0 x‖ ≤ B) ∧
      ∀ n, (∀ t ∈ Icc 0 T, |amplitude q (u n) t| ≤ B) ∧
        ∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict (interior A),
          ‖(amplitude q (u n) t • v.val 0 : H (interior A)) x‖ ≤ B := by
  obtain ⟨K,hK,hl,hb⟩ := d.uniform (‖projection c q‖ * M)
  refine ⟨K,hK,fun B hB => ⟨(hb B hB).1,fun n => ?_⟩⟩
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) : |amplitude q (u n) t| ≤ ‖projection c q‖ * M :=
    amplitude_bound hp (hw n) (hu n) (hm n t ht)
  exact ⟨fun t ht => (hv t ht).trans (hl.trans hB),(hb B hB).2 T _ hv⟩

end Physical

end SingleControl.ImpulseGeneral.NormalProfile
