module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusCriterion.Estimate
public import ScalarForcing.Insertion

/-! # Reference comparison for a finite family with an arbitrary labelling -/

@[expose] public noncomputable section
namespace Planar.TorusCriterion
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

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {m : ℕ} {ν T h : ℝ} {D : SmoothFreeEvolution.Data ν} {Q : ℝ → ℝ}
    {e : Evolution C(K,phase m)}

omit [TopologicalSpace K] [CompactSpace K] in
/-- Choose one representative of each reference curve. The parameter
assignment may be discontinuous, so the patch of a curve is the closure
of the set on which it was chosen. -/
theorem finite_patches {V : Type*} (v : K → V) (hv : (range v).Finite) :
    ∃ I : Finset K, ∀ q, ∃ p ∈ I, v q = v p := by
  classical
  let pick : range v → K := fun p => p.property.choose
  have he (p : range v) : v (pick p) = p.val := p.property.choose_spec
  let _ := hv.fintype
  refine ⟨Finset.univ.image pick,fun q => ?_⟩
  let t : range v := ⟨v q,mem_range_self q⟩
  exact ⟨pick t,Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩,(he t).symm⟩

/-- This variant of the reference comparison retains the last impulse.
It can be joined to the next prescribed velocity change before both
are implemented. All labels share the force. -/
theorem finite_comparison (hν : 0 < ν) (hm : 1 ≤ m) (H : Model e hν D Q)
    {a M u r R : ℝ} (ha : 0 ≤ a) (hT : 0 < T) (ht : a+T ≤ e.terminalTime)
    (hM : 0 ≤ M) (hu : 0 < u)
    (hcmp : (comparisonConstant m * r)^2 < u) (hR : R ≤ 1/2)
    (hcost : (u + (Q (a+T) - Q a)) * Real.exp (rate m ν (M+1)*T) < R)
    (v : K → Reference ν T) (hf : (range v).Finite)
    (hhigh : ∀ p, ∀ t ∈ Icc (0:ℝ) T, ‖realize (m+3) ((v p).state t)‖ ≤ M)
    (hsame : ∀ p q, (v p).force = (v q).force)
    (hj : Jumps e (fun W p => (W p).val) v)
    (x : C(K,phase m)) (hx : ∀ p, dist (x p).val (realize m ((v p).state 0)) < r) :
    ∃ y z, Shortens e a (a+T) x y ∧ e.Relates y z ∧
      ∀ p, dist (z p).val (realize m ((v p).state T)) < Real.sqrt R := by
  let C := rate m ν (M+1)
  have hη : ∀ᶠ η : ℝ in 𝓝[>] 0,
      (u + (Q (a+T) - Q a + 3*η*T)) * Real.exp (C*T) < R := by
    have hc : Continuous (fun η => (u + (Q (a+T) - Q a + 3*η*T)) * Real.exp (C*T)) := by
      fun_prop
    exact nhdsWithin_le_nhds ((hc.tendsto 0).eventually (Iio_mem_nhds (by simpa using hcost)))
  obtain ⟨η,hη₀,hsmall⟩ := (eventually_mem_nhdsWithin.and hη).exists
  have hη' : 0 < η := hη₀
  obtain ⟨I,hI⟩ := finite_patches v hf
  let patch := fun p => closure {q | v q = v p}
  have hp (p : K) : ∀ q ∈ patch p, dist (x q).val (realize m ((v p).state 0)) ≤ r := by
    have hh : patch p ⊆ {q | dist (x q).val (realize m ((v p).state 0)) ≤ r} := by
      apply closure_minimal _ (isClosed_le
        ((continuous_subtype_val.comp x.continuous).dist continuous_const) continuous_const)
      intro q (he : v q = v p)
      exact (he ▸ (hx q).le : dist (x q).val (realize m ((v p).state 0)) ≤ r)
    exact fun _ h => hh h
  have hcov (q : K) : ∃ p ∈ I, q ∈ patch p := by
    obtain ⟨p,hp,he⟩ := hI q
    exact ⟨p,hp,subset_closure he⟩
  let A : Cover (fun W : C(K,phase m) => fun p => (W p).val) v x 0 u η (M+1) :=
    { centers := I
      patch := patch
      closed := fun _ => isClosed_closure
      covers := hcov
      initial := by
        intro p q hq
        have h := hp p q hq
        rw [dist_eq_norm] at h
        exact (pow_le_pow_left₀ (energyNorm_nonneg _ _) ((energyNorm_le _ _).trans
          (mul_le_mul_of_nonneg_left h (comparisonConstant_nonneg _))) 2).trans_lt hcmp
      force := by
        intro p q _ t _
        rw [projected,projected,hsame p q,sub_self,energyNorm_zero]
        exact hη'.le
      terminal := by
        intro p q _
        change dist (0 : Sobolev (m:ℝ)) _ < _
        rw [dist_zero_left]
        exact lt_of_le_of_lt ((PhysicalFreeBounds.realize_norm_mono
          (show m ≤ m+3 by omega) _).trans (hhigh p T (right_mem_Icc.mpr hT.le)))
            (lt_add_one _) }
  obtain ⟨L,hL,d,hd,hl⟩ := local_finite D hν m hm v hhigh A.centers
  obtain ⟨y,z,hy,hz,h⟩ := A.replace (H.free _ hM) hj
    (continuous_subtype_val.comp continuous_eval) (rate_nonneg m hν (by positivity))
    H.mono ha ht hT hu hη' hR hsmall hL hd hl
  refine ⟨y,z,hy,hz,fun q => ?_⟩
  obtain ⟨p,hp',he⟩ := hI q
  have hb := h p hp' q (subset_closure he)
  rw [he,dist_eq_norm]
  exact (norm_le_energy m _ (H.real (z q)) _).trans_lt (Real.lt_sqrt_of_sq_lt hb)

end Planar.TorusCriterion
