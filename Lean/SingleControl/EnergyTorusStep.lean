module

public import SingleControl.EnergyTorusEstimate

/-! # Approximation of one forced Euler segment by short available pulses -/

@[expose] public noncomputable section
namespace SingleControl.Energy.Torus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open Families PairedReference ForcedSpace ForcedEvolution PairedMesh
open PhysicalForcedReference DerivativeEnergyNorm HigherEnergyEvolution ForcedStability
open ScalarForcing ScalarForcing.Insertion

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {m : ℕ} {ν T h : ℝ} {D : SmoothFreeEvolution.Data ν} {Q : ℝ → ℝ}
    {e : Evolution C(K,phase m)}

open CanonicalLinearizedProjection (Family)
open Planar.TorusCriterion (finite_comparison)
open PhysicalPhaseSpace (projection_realize)
open TorusSobolev (projection)

variable {F : Family} {Y : ℝ → SmoothField}

/-- A single forced segment of a rapid passage. The entrance radius
is independent of the finite set of perturbations. The scale can be
chosen after this set is fixed. -/
theorem forced_step (hν : 0 < ν) (hm : 1 ≤ m) (H : Model e hν D Q) (hh : 0 < h)
    (hY : Driven F h Y) (hF : ∀ t ∈ Icc 0 h, realize m (field F t) ∈ ambient e H.idle)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ V : K → ℝ → SmoothField, (range V).Finite →
      (∀ p, Coast.Affine ν h Y (V p)) →
      Step e h (Y 0) (Y h) (fun p => V p 0) (fun p => V p h) r ε := by
  let E := ConstructedSmoothEvolution.smoothForce ν hν
  obtain ⟨B,hB,hhigh⟩ := high E hν.le hh hY m hm
  let L := B*h
  have hL : 0 ≤ L := mul_nonneg hB hh.le
  obtain ⟨η,hη,u,hu,R,hhalf,hηε,hcmp,hsmall⟩ :=
    PairedRapid.tolerances m (rate m ν (L+1)) hε
  obtain ⟨d,hd,hd'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous H.cont) η hη
  refine ⟨η+η,by positivity,?_⟩
  intro V hf hv
  let _ : Finite (range V) := hf.to_subtype
  have hV (w : range V) : Coast.Affine ν h Y w.val := by
    obtain ⟨p,hp⟩ := w.property
    rw [← hp]
    exact hv p
  have hbound := eventually_all.mpr (fun w : range V =>
    hhigh _ ((hV w).sol 0 (left_mem_Icc.mpr hh.le)))
  have hnear := eventually_all.mpr (fun w : range V => endpoint E hν.le hh hY (hV w) m hη)
  have htime : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ*h < min d 1 :=
    nhdsWithin_le_nhds ((continuous_id.mul continuous_const).continuousAt.eventually
      (Iio_mem_nhds (by simpa using lt_min hd zero_lt_one : id (0:ℝ) * h < min d 1)))
  filter_upwards [eventually_mem_nhdsWithin,htime,hbound,hnear] with δ hδ hδ' hb hn
  change 0 < δ at hδ
  intro a ha ht x hx
  let T := δ*h
  have hT : 0 < T := mul_pos hδ hh
  have hcost : (u + (Q (a+T) - Q a)) * Real.exp (rate m ν (L/T+1)*T) < R := by
    have hw := hd' (a+T) ⟨by positivity,ht⟩ a ⟨ha,by linarith⟩
      (by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hT]; exact hδ'.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at hw
    have hq : Q (a+T)-Q a < η := (le_abs_self _).trans_lt hw
    exact ((mul_le_mul_of_nonneg_right (add_le_add le_rfl hq.le) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (PairedRapid.rate_bound m hν hT (hδ'.le.trans (min_le_right _ _))))
        (add_nonneg hu.le hη.le))).trans_lt hsmall
  let g := rapid F δ
  have hw (w : range V) : δ⁻¹ • Y 0 + w.val 0 ∈ solenoidalFields :=
    solenoidalFields.add_mem
      (solenoidalFields.smul_mem _ (hY.sol 0 (left_mem_Icc.mpr hh.le)))
      ((hV w).sol 0 (left_mem_Icc.mpr hh.le))
  let ref := fun w : range V => E.reference _ (hw w) g T
  let v := fun p => ref ⟨V p,mem_range_self p⟩
  have hfin : (range v).Finite := (finite_range ref).subset
    (range_subset_iff.mpr fun p => mem_range_self (f := ref) ⟨V p,mem_range_self p⟩)
  have scaled {t : ℝ} (ht : t ∈ Icc 0 T) : t/δ ∈ Icc 0 h := by
    refine ⟨div_nonneg ht.1 hδ.le,(div_le_iff₀ hδ).mpr ?_⟩
    rw [mul_comm]
    exact ht.2
  have hj : Jumps e (fun W p => (W p).val) v := by
    refine jumps_of_mem e H.idle v ?_ ?_
    · change Continuous (fun z : K × Icc (0:ℝ) T => realize m (field (rapid F δ) z.2))
      simp only [rapid_value,map_smul]
      exact ((hY.cont m).comp_continuous
        ((continuous_subtype_val.comp continuous_snd).div_const δ)
        (fun z => scaled z.2.property)).const_smul _
    · intro p t ht
      change projection (m:ℝ) (realize m (field (rapid F δ) t)) ∈ _
      rw [rapid_value, projection_realize _ _ (solenoidalFields.smul_mem _ (hY.force _ (scaled ht))),
        map_smul]
      exact Submodule.smul_mem _ _ (hF _ (scaled ht))
  have hsize (p : K) (t : ℝ) (ht' : t ∈ Icc (0:ℝ) T) :
      ‖realize (m+3) ((v p).state t)‖ ≤ L/T := by
    apply (le_div_iff₀ hT).mpr
    unfold T L
    rw [← mul_assoc,mul_comm _ δ]
    exact mul_le_mul_of_nonneg_right (hb ⟨V p,mem_range_self p⟩ t ht') hh.le
  have hinit (p : K) : dist (x p).val (realize m ((v p).state 0)) < η+η := by
    change dist (x p).val (realize m (E.curve (δ⁻¹ • Y 0 + V p 0) g 0)) < η+η
    rw [E.initial,map_add,map_smul]
    exact hx p
  obtain ⟨y,z,hy,hz,h⟩ := finite_comparison hν hm H ha hT ht (div_nonneg hL hT.le)
    hu hcmp hhalf hcost v hfin hsize (fun _ _ => rfl) hj x hinit
  refine ⟨y,z,hy,hz,fun p => ?_⟩
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (h p) (hn ⟨V p,mem_range_self p⟩)).trans
    (by linarith))

end SingleControl.Energy.Torus
