module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ScaleContinuity

/-!
# Joint continuity of free physical endpoints

The free solution with a fixed initial field gives a common reference
bound on the whole time interval. Stability therefore controls the
perturbation of the initial field independently of the positive time.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.FreeTime

open Set Filter FlowAnalysis RealSmoothSobolev TorusSobolev
open PhysicalActuatorCoefficients PhysicalControlWords PhysicalSobolevLowering
open PhysicalControlReachability PhysicalPhaseSpace ScaleContinuity
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

set_option maxHeartbeats 600000 in
theorem continuous {K : Type*} [TopologicalSpace K]
    {ν : ℝ} (hν : 0 < ν) (m : ℕ) (hm : 4 ≤ m)
    (v : K → SmoothField) (hv : ∀ p, v p ∈ solenoidalFields)
    (hc : Continuous (fun p => realize m (v p))) (Δ : ℝ) (hΔ : 0 < Δ) :
    Continuous (fun z : Ioc (0:ℝ) Δ × K =>
      realize m ((ConstructedSmoothEvolution.freeData ν hν).curve (v z.2) z.1)) := by
  let D := ConstructedSmoothEvolution.freeData ν hν
  let g : Fin 2 → SmoothField := 0
  let c : ℝ → Fin 2 → ℝ := 0
  have had : ∀ S t, IsAdmissible t S c :=
    fun S t => admissible S continuous_zero (by simp [c])
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := half_pos hε
  obtain ⟨M,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (SmoothFreeEvolution.continuousOn_interval D (m+3) (v p.2) (hv p.2) Δ)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 ⟨le_rfl,hΔ.le⟩)
  obtain ⟨ρ,hρ,hs⟩ := stable_uniform m hm g hν hΔ hM he
  have ht : ContinuousAt (fun z : Ioc (0:ℝ) Δ × K =>
      realize m (D.curve (v p.2) z.1)) p :=
    (D.hasDerivAt _ (hv p.2) m _ p.1.property.1.le).continuousAt.comp (f := fun z : Ioc (0:ℝ) Δ × K => (z.1 : ℝ))
      (continuous_subtype_val.comp continuous_fst).continuousAt
  filter_upwards [Metric.tendsto_nhds.mp ((hc.comp continuous_snd).tendsto p) _ hρ,
    Metric.tendsto_nhds.mp ht _ he] with q hq hq'
  let t : ℝ := q.1
  have ht₀ : 0 < t := q.1.property.1
  have htΔ : t ≤ Δ := q.1.property.2
  let u := ofArc (freeArc D m (physicalSpan g) (v q.2) (hv q.2) ht₀.le)
  let w := ofArc (freeArc D (m+3) (physicalSpan g) (v p.2) (hv p.2) ht₀.le)
  have hwb : ∀ s ∈ Icc 0 t, ‖realize (m+3) (w.state s)‖ ≤ M := by
    intro s hs
    change ‖realize (m+3) (D.curve (v p.2) (clamp t s))‖ ≤ M
    rw [clamp_eq hs]
    exact hb s ⟨hs.1,hs.2.trans htΔ⟩
  have hu := hs ht₀ htΔ u w c c (had _ _) (had _ _)
    (fun _ => by change (0:SmoothField) = _; simp [c])
    (fun _ => by change (0:SmoothField) = _; simp [c]) hwb
    (by rw [lowerNat_realize,← dist_eq_norm]; exact hq)
    (by simp) (by simpa using hρ)
  rw [lowerNat_realize,← dist_eq_norm] at hu
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hu hq').trans_eq (add_halves ε))

end ControlFoundations.FreeTime
