module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.Periodization

@[expose] public section

/-!
# Local integrability of actual compact-support periodization

No continuity is required here.  A compactly supported locally integrable
function is globally integrable, and its lattice translates remain
integrable by translation invariance of Lebesgue measure.  On each compact
set, the existing actual periodization equals one finite sum over the
explicit active lattice indices.  Thus its integral on that set is finite.
This also proves integrability after multiplication by any continuous
compactly supported test.
-/

noncomputable section

namespace FlowAnalysis.IntegrablePeriodization

open Set MeasureTheory Periodization

/-- Compact support converts actual local integrability into actual global
integrability, without requiring continuity at the singularities. -/
theorem integrable_of_locallyIntegrable_hasCompactSupport {f : Plane → ℝ}
    (hf : LocallyIntegrable f) (hc : HasCompactSupport f) : Integrable f :=
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).mp
    (hf.integrableOn_isCompact hc.isCompact)

/-- Translation preserves local integrability by the actual translation
homeomorphism and translation invariance of Lebesgue measure. -/
theorem locallyIntegrable_add_right {f : Plane → ℝ} (hf : LocallyIntegrable f)
    (a : Plane) : LocallyIntegrable (fun p => f (p + a)) := by
  have hmap : LocallyIntegrable f (Measure.map (Homeomorph.addRight a) volume) := by
    simpa only [Homeomorph.coe_addRight, map_add_right_eq_self] using hf
  simpa only [Function.comp_def, Homeomorph.coe_addRight] using
    (locallyIntegrable_map_homeomorph (Homeomorph.addRight a)).mp hmap

/-- The actual lattice periodization is locally integrable.  A single
finite set of translates suffices on each tested compact set. -/
theorem locallyIntegrable_periodize {L : ℝ} (hL : 0 < L) {f : Plane → ℝ}
    (hf : LocallyIntegrable f) (hc : HasCompactSupport f) :
    LocallyIntegrable (periodize L f) := by
  have hi := integrable_of_locallyIntegrable_hasCompactSupport hf hc
  obtain ⟨B, hB⟩ := exists_support_bound hc
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨A, hA⟩ := hK.isBounded.exists_norm_le
  have hsum : Integrable (fun p : Plane =>
      ∑ n ∈ activeIndices hL B A, f (p + shift L n)) :=
    integrable_finsetSum _ (fun n _ => hi.comp_add_right (shift L n))
  apply hsum.integrableOn.congr_fun _ hK.measurableSet
  intro p hp
  exact (periodize_eq_sum_of_support_bound hL hB (hA p hp)).symm

theorem periodize_integrableOn_compact {L : ℝ} (hL : 0 < L) {f : Plane → ℝ}
    (hc : HasCompactSupport f) (hf : LocallyIntegrable f) {K : Set Plane}
    (hK : IsCompact K) : IntegrableOn (periodize L f) K :=
  (locallyIntegrable_periodize hL hf hc).integrableOn_isCompact hK

/-- Multiplication by a compact continuous test gives a genuine globally
integrable product of the periodized singular function and the test. -/
theorem integrable_periodize_mul {L : ℝ} (hL : 0 < L) {f φ : Plane → ℝ}
    (hc : HasCompactSupport f) (hf : LocallyIntegrable f)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun p => periodize L f p * φ p) := by
  simpa only [smul_eq_mul] using
    (locallyIntegrable_periodize hL hf hc).integrable_smul_right_of_hasCompactSupport hφ hφc

end FlowAnalysis.IntegrablePeriodization
