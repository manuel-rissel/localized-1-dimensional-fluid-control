module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedEvolution
public import ControlFoundations.ForcedReach
public import ControlFoundations.ForceShift
public import ControlFoundations.ForceCauchy
public import ControlFoundations.EnergyConvergence
public import ControlFoundations.SmoothReference

@[expose] public section

/-!
# Physical solutions supplied by continuous paths in the closed phase space

Every positive-time evaluation of a limiting path is a physical endpoint
for the same prescribed force. Restriction to a shorter interval retains
the original physical weak solution and its energy balance.
-/

noncomputable section

namespace ControlFoundations.ForcedEvolution

open FlowAnalysis Set Filter MeasureTheory RealSmoothSobolev PhysicalForcedReference
open PhysicalObservations Registry EnergyApproximation
open CanonicalLinearizedProjection (Family)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

theorem solution_restrict {ν T t : ℝ} {x : L2} {u f : ℝ → L2}
    (hu : Solution ν T x f u) (ht : t ≤ T) : Solution ν t x f u := by
  have h : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht
  have hμ := Measure.restrict_mono_set (volume : Measure ℝ) h
  refine ⟨hu.initial, hu.continuous.mono h, fun s hs => hu.solenoidal s (h hs),
    ⟨hu.energy_class.1.mono_measure hμ, hu.energy_class.2.1.filter_mono (ae_mono hμ),
      hu.energy_class.2.2.mono_measure hμ⟩, ?_, hu.dissipation_integrable.mono_set h,
    hu.power_integrable.mono_set h, fun s hs => hu.balance s (h hs)⟩
  intro φ hφ hd
  obtain ⟨hi,he⟩ := hu.momentum φ hφ hd
  exact ⟨hi.mono_set h, fun s hs => he s (h hs)⟩

theorem solution_path (m : ℕ) {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    {f : ℝ → L2} (hf : MemLp f 2 (volume.restrict (Icc 0 T)))
    (F : ℕ → Family) (hh : Tendsto (fun n => ∫ t in Icc 0 T,
      ‖physical (field (F n) t) - f t‖ ^ 2) atTop (𝓝 0))
    (x : phase m) (z : C(Icc (0:ℝ) T, phase m))
    (hz : z ⟨0,le_rfl,hT.le⟩ = x ∧
      ∃ v : ℕ → Reference (ν / period ^ 2) T, (∀ n, (v n).force = F n) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t : Icc (0:ℝ) T,
          ‖realize m ((v n).state t) - (z t).val‖ < ε) :
    ∃ u, Solution ν T (realization m x.val) f u ∧
      ∀ t : Icc (0:ℝ) T, u t = realization m (z t).val := by
  obtain ⟨hi,v,hv,he⟩ := hz
  have hp (t : Icc (0:ℝ) T) :
      Tendsto (fun n => velocity (v n) t) atTop (𝓝 (realization m (z t).val)) := by
    have h : Tendsto (fun n => realize m ((v n).state t)) atTop (𝓝 (z t).val) := by
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      obtain ⟨N,hN⟩ := he ε hε
      exact ⟨N,fun n hn => by rw [dist_eq_norm]; exact hN n hn t⟩
    simpa only [Function.comp_def,realization_realize,velocity] using
      ((realization m).continuous.tendsto _).comp h
  have hx := hp ⟨0,le_rfl,hT.le⟩
  rw [hi] at hx
  obtain ⟨u,hu,hl,_⟩ := convergence hν hT v hx hf (by simpa only [drive,hv] using hh)
    (fun n => SmoothReference.solution hν hT (v n))
  exact ⟨u,hu,fun t => tendsto_nhds_unique (hl.tendsto_at t.property) (hp t)⟩

theorem flow_solution (m : ℕ) {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    {f : ℝ → L2} (hf : MemLp f 2 (volume.restrict (Icc 0 T)))
    (F : ℕ → Family) (hh : Tendsto (fun n => ∫ t in Icc 0 T,
      ‖physical (field (F n) t) - f t‖ ^ 2) atTop (𝓝 0))
    (x : phase m) (z : C(Icc (0:ℝ) T, phase m))
    (hz : z ⟨0,le_rfl,hT.le⟩ = x ∧
      ∃ v : ℕ → Reference (ν / period ^ 2) T, (∀ n, (v n).force = F n) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t : Icc (0:ℝ) T,
          ‖realize m ((v n).state t) - (z t).val‖ < ε)
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ T) :
    ∃ u, Solution ν t (realization m x.val) f u ∧ u t = realization m (z ⟨t,ht.le,ht'⟩).val := by
  obtain ⟨u,hu,he⟩ := solution_path m hν hT hf F hh x z hz
  exact ⟨u,solution_restrict hu ht',he ⟨t,ht.le,ht'⟩⟩

/-- The prescribed force on an arbitrary translated subinterval generates
a continuous family of physical solution paths in the normalized phase space. -/
theorem physical_flow {ν T : ℝ} {r : ℕ} {f : ℝ → L2}
    (hν : 0 < ν) (hT : 0 < T) (hf : PrescribedForce r T f) :
    ∃ E : C(phase (max 2 r), C(Icc (0 : ℝ) T, phase (max 2 r))),
      ∀ x : phase (max 2 r), ∃ u, Solution ν T (realization (max 2 r) x.val) f u ∧
        ∀ t : Icc (0:ℝ) T, u t = realization (max 2 r) (E x t).val := by
  obtain ⟨F,hh,hc,_⟩ := ForceDensity.cauchy_sequence hf
  obtain ⟨E,hE⟩ := exists_flow (max 2 r) (by omega)
    (div_pos hν (sq_pos_of_pos period_pos)) hT F hc
  exact ⟨E,fun x => solution_path _ hν hT (memLp_data hf.1) F hh x (E x) (hE x)⟩

theorem free_endpoint {ν T : ℝ} {r : ℕ} {f : ℝ → L2}
    (hν : 0 < ν) (hf : PrescribedForce r T f) :
    ForcedReach.FreeEndpoint (max 2 r) ν T f := by
  intro a b ha hb hab
  have hd := sub_pos.mpr hab
  have hf' := ForceCost.shift_prescribed hf ha hd.le (by rwa [add_sub_cancel])
  obtain ⟨E,hE⟩ := physical_flow hν hd hf'
  let t : Icc (0 : ℝ) (b-a) := ⟨b-a,hd.le,le_rfl⟩
  refine ⟨⟨fun x => E x t, E.continuous.eval continuous_const⟩, ?_⟩
  intro x
  obtain ⟨u,hu,he⟩ := hE x
  exact ⟨u,hu,he t⟩

end ControlFoundations.ForcedEvolution
