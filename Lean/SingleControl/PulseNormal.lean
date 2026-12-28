module
public import SingleControl.PulseNormalSequence

/-! # Normal profiles of the common pulse estimate -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral.NormalProfile
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.WallData (Wall)
open SingleControl.Cone.Rough (time)
open SingleControl.ImpulseGeneral.ExtensionBounds (jet jet_path continuous_jet)
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open scoped ContDiff Topology

variable {T M : ℝ} {q a : ℝ → ℝ} {f : ℝ → ℝ → ℝ}

/-- On a nondegenerate compact time interval the essential bound on
the smooth arclength trace holds also at every sampling time. -/
theorem trace_bound {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Wall dom}
    (hT : 0 < T) (hs : ContDiff ℝ ∞ (Function.uncurry f))
    (hm : ∀ᵐ t ∂time T, ‖jet c hs t‖ ≤ M) : ∀ t ∈ Icc 0 T, ‖jet c hs t‖ ≤ M := by
  have he : (fun t => max M ‖jet c hs t‖) =ᵐ[time T] fun _ => M :=
    hm.mono fun _ ht => max_eq_left ht
  intro t ht
  exact (le_max_right _ _).trans_eq (Measure.eqOn_Icc_of_ae_eq volume hT.ne he
    (continuous_const.max (continuous_jet c hs).norm).continuousOn continuousOn_const ht)

variable {A E Γ : Set Plane} {L δ : ℝ} {fr : Frame L} {dom : Domain (interior A) Γ}
    {c : Wall dom} {w : ℕ → ℝ → ℝ → ℝ} {u : ℕ → ℝ → ℝ}

/-- The physical normal data are obtained simultaneously from the smooth
zero-integral profile and the C² traces. The spatial lift and the constant
work for the entire mesh sequence. The scalar signal is normalized to zero
for the zero profile, which leaves the imposed normal traces unchanged. -/
theorem realize (tube : Tube fr A E δ) (hL : c.L = L)
    (hq : ContDiff ℝ ∞ q) (hp : Function.Periodic q L) (h₀ : (∫ x in (0:ℝ)..L, q x) = 0)
    (hw : ∀ n, ContDiff ℝ ∞ (Function.uncurry (w n)))
    (hu : ∀ n t r, w n t r = u n t * q r)
    (hs : ContDiff ℝ ∞ (Function.uncurry f)) (hf : ∀ t r, f t r = a t * q r)
    (hT : 0 < T)
    (hm : ∀ n, ∀ᵐ t ∂time T, ‖jet c (hw n) t‖ ≤ M)
    (h : Tendsto (fun n => jet_path c (hw n) T) atTop (𝓝 (jet_path c hs T))) :
    ∃ (s : Switched.Stream) (v : H1 (interior A)) (K : ℝ),
      Lift dom fr q s v ∧ (q = 0 → s = zero ∧ v = 0) ∧
      (∀ n t r, AppendixWall.normalSignal dom s (amplitude q (u n)) t (fr.point r) = w n t r) ∧
      (∀ t r, AppendixWall.normalSignal dom s (amplitude q a) t (fr.point r) = f t r) ∧
      (∀ n, ContDiff ℝ ∞ (amplitude q (u n)) ∧ tsupport (amplitude q (u n)) ⊆ tsupport (w n)) ∧
      (∀ n, ⇑(signal c q (hw n) T) =ᵐ[time T] amplitude q (u n)) ∧
      ⇑(signal c q hs T) =ᵐ[time T] amplitude q a ∧
      Tendsto (fun n => signal c q (hw n) T) atTop (𝓝 (signal c q hs T)) ∧
      0 ≤ K ∧ ∀ B : ℝ, K ≤ B →
        (∀ᵐ x ∂volume.restrict (interior A), ‖v.val 0 x‖ ≤ B) ∧
        ∀ n, (∀ t ∈ Icc 0 T, |amplitude q (u n) t| ≤ B) ∧
          ∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict (interior A),
            ‖(amplitude q (u n) t • v.val 0 : H (interior A)) x‖ ≤ B := by
  obtain ⟨s,v,d,hz⟩ := select tube dom hq hp h₀
  have hp' : Function.Periodic q c.L := hL.symm ▸ hp
  obtain ⟨K,hK⟩ := d.uniform_of_traces hp' hw hu (fun n => trace_bound hT (hw n) (hm n))
  exact ⟨s,v,K,d,hz,fun n => d.trace_amplitude tube (hu n),d.trace_amplitude tube hf,
    fun n => ⟨amplitude_smooth (hw n) (hu n),amplitude_support (hu n)⟩,
    fun n => signal_ae hp' (hw n) (hu n) T,signal_ae hp' hs hf T,signal_tendsto q hw hs h,hK⟩

end SingleControl.ImpulseGeneral.NormalProfile
