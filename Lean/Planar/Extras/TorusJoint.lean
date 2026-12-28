module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Periodic.Flow
public import Planar.Extras.TorusJoint.Approx
public import Planar.Extras.TorusJoint.Paths
public import Planar.Extras.TorusJoint.Topology

/-! # Lemma A.1(iii) on the torus -/

@[expose] public noncomputable section
namespace Planar.Extras.TorusJoint

open FlowAnalysis Set Filter MeasureTheory RealSmoothSobolev TorusSobolev ControlFoundations
open ControlFoundations.Registry
open ControlFoundations.ForcedEvolution (phase)
open ControlFoundations.PhysicalObservations (realization)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

/-- The two-time strong propagator, including its physical meaning. -/
def Joint (m : ℕ) (ν T : ℝ) (f : ℝ → L2) : Prop :=
  ∃ S : ℝ → ℝ → phase m → phase m,
    (∀ s ∈ Icc 0 T, ∀ x, S s s x = x) ∧
    (∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T → ∀ x : phase m,
      ∃ u, Solution ν (t-s) (realization m x.val) (fun r => f (s+r)) u ∧
        ∀ r ∈ Icc 0 (t-s), u r = realization m (S (s+r) s x).val) ∧
    ContinuousOn (fun p : ℝ × ℝ × phase m => S p.2.1 p.1 p.2.2)
      {p | 0 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ T} ∧
    ∀ K : Set (phase m), IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → t - s < δ →
        ∀ x ∈ K, dist (S t s x) x < ε

/-- The requested result is a proof of this proposition. -/
def Goal : Prop :=
  ∀ {m : ℕ} {ν T : ℝ} {f : ℝ → L2}, 1 ≤ m → 0 < ν → 0 < T →
    MemL2Hs (m-1) T f → (∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) →
    Joint m ν T f

open PhysicalForcedReference
open CanonicalLinearizedProjection (Family)
open ControlFoundations.PhysicalObservations (physical)

set_option maxHeartbeats 1600000

/-- Restrict the approximating references before passing to the physical
equation. The identified drive is the original translated force, and no
value of the drive beyond the terminal time is needed. -/
theorem solution_on_prefix {m : ℕ} {ν T d s : ℝ} {f : ℝ → L2}
    (hν : 0 < ν) (hT : 0 < T) (hs : 0 ≤ s) (hd : 0 < d) (hend : s+d ≤ T)
    (hf : MemL2Hs (m-1) T f) (F : ℕ → Family)
    (hfF : Tendsto (fun n => ∫ t in Icc 0 d,
      ‖physical (field (ForceCost.shift s (F n)) t) - f (s+t)‖ ^ 2) atTop (𝓝 0))
    (x : phase m) (z : C(Icc (0 : ℝ) T, phase m))
    (hi : z ⟨0, le_rfl, hT.le⟩ = x)
    (v : ℕ → Reference (ν / period ^ 2) T)
    (hv : ∀ n, (v n).force = ForceCost.shift s (F n))
    (hz : Tendsto (fun n => ForcedEvolution.path m (v n)) atTop (𝓝 z)) :
    ∃ u, Solution ν d (realization m x.val) (fun r => f (s+r)) u ∧
      ∀ r ∈ Icc 0 d, ∀ hr : r ∈ Icc 0 T, u r = realization m (z ⟨r, hr⟩).val := by
  have hdT := (le_add_of_nonneg_left hs).trans hend
  let e : C(Icc (0 : ℝ) d, Icc (0 : ℝ) T) :=
    ⟨fun r => ⟨r.val, r.property.1, r.property.2.trans hdT⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hf' := EnergyApproximation.memLp_data (ForceCost.shift_mem hf hs hend)
  have hlim : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t : Icc (0 : ℝ) d,
      ‖realize m (((v n).restrict d hdT).state t) - (z.comp e t).val‖ < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz ε hε
    refine ⟨N, fun n hn t => ?_⟩
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist (e t)).trans_lt (hN n hn)
  obtain ⟨u, hu, he⟩ := ForcedEvolution.solution_path m hν hd hf'
    (fun n => ForceCost.shift s (F n)) hfF x (z.comp e)
    ⟨hi, fun n => (v n).restrict d hdT, hv, hlim⟩
  exact ⟨u, hu, fun r hr _ => he ⟨r, hr⟩⟩

/-- Lemma A.1(iii) for the strong periodic phase spaces. The choice of
path depends only on the starting time and the initial state. All
terminal times are evaluations of that same path. -/
theorem lemma_A_1_iii : Goal := by
  intro m ν T f hm hν hT hf hr
  obtain ⟨F, hc, hfF⟩ := force_data (m := m) hT hf hr
  obtain ⟨E, hE, hpath⟩ := joint_paths hm (div_pos hν (sq_pos_of_pos period_pos)) hT hc
  have hi : ∀ s ∈ Icc 0 T, ∀ x, evalFlow E s s x = x := by
    intro s hs x
    have hd : s - s ∈ Icc 0 T := by rw [sub_self]; exact ⟨le_rfl, hT.le⟩
    rw [evalFlow_apply E hs hd]
    simpa only [sub_self] using (hpath ⟨s, hs⟩ x).1
  have hcont := evalFlow_continuous (E := E) hE
  refine ⟨evalFlow E, hi, ?_, hcont, compact_diagonal hi hcont⟩
  intro s t hs hst ht x
  have hsT : s ∈ Icc 0 T := ⟨hs, hst.le.trans ht⟩
  have hd := sub_pos.mpr hst
  have hend : s + (t - s) ≤ T := by rwa [add_sub_cancel]
  obtain ⟨h₀, v, hv, hz⟩ := hpath ⟨s, hsT⟩ x
  obtain ⟨u, hu, he⟩ := solution_on_prefix hν hT hs hd hend hf F
    (hfF s (t-s) hs hd.le hend) x (E ⟨s, hsT⟩ x) h₀ v hv hz
  refine ⟨u, hu, ?_⟩
  intro r hr
  have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ((sub_le_self t hs).trans ht)⟩
  have hds : s+r-s ∈ Icc 0 T := by rwa [add_sub_cancel_left]
  rw [evalFlow_apply E hsT hds]
  simpa only [add_sub_cancel_left] using he r hr hrT

end Planar.Extras.TorusJoint
