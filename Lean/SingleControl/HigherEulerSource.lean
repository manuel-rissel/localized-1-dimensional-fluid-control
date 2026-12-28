module
public import Planar.Linearised.Material

/-! Integrable sources in the linearised Euler equation.

Pulling the source back to a fixed reference time replaces a varying
kernel by one Bochner primitive. This proves joint continuity in both
times with no continuity hypothesis on the source. -/

@[expose] public noncomputable section
namespace SingleControl.HigherEuler
open Planar.Linearised Set Filter MeasureTheory
open scoped Interval Topology
variable {S : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "I" => Time S
variable {U : Kernel S E} {N : Perturbation S E} {g : ℝ → E} {x : E} {s t : Time S}

def source (U : Kernel S E) (g : ℝ → E) (t : I) (r : ℝ) :=
  U.op t (U.clip r) (g r)

omit [CompleteSpace E] in
theorem source_bound (U : Kernel S E) (g : ℝ → E) (t : I) (r : ℝ) :
    ‖source U g t r‖ ≤ U.bound * ‖g r‖ :=
  ((U.op t (U.clip r)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (U.estimate _ _) (norm_nonneg _))

omit [CompleteSpace E] in
theorem source_int (U : Kernel S E) (hg : IntegrableOn g (Icc 0 S)) (t : I) :
    IntegrableOn (source U g t) (Icc 0 S) := by
  apply (hg.norm.const_mul U.bound).mono' _
  · exact Eventually.of_forall (source_bound U g t)
  exact U.strong.comp_aestronglyMeasurable
    (((continuous_const (y := t)).prodMk U.clip_continuous).aestronglyMeasurable.prodMk
      hg.aestronglyMeasurable)

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem between_int (hg : IntegrableOn g (Icc 0 S)) (s t : I) :
    IntervalIntegrable g volume (s:ℝ) t :=
  intervalIntegrable_iff.mpr (hg.mono_set
    (uIoc_subset_uIcc.trans (uIcc_subset_Icc s.property t.property)))

theorem integral_rebase (hu : U.Transport) (hg : IntegrableOn g (Icc 0 S))
    (s t b : I) :
    (∫ r in (s:ℝ)..(t:ℝ), source U g t r) =
      U.op t b (∫ r in (s:ℝ)..(t:ℝ), source U g b r) := by
  rw [← (U.op t b).intervalIntegral_comp_comm (between_int (source_int U hg b) s t)]
  simp only [source,hu.comp]

theorem integral_continuous (hu : U.Transport) (hg : IntegrableOn g (Icc 0 S)) :
    Continuous (fun p : I × I => ∫ r in (p.1:ℝ)..(p.2:ℝ), source U g p.2 r) := by
  let b : I := ⟨0,left_mem_Icc.mpr U.time⟩
  let f := fun t : ℝ => ∫ r in (b:ℝ)..t, source U g b r
  have hi := source_int U hg b
  have hf : ContinuousOn f (Icc 0 S) := by
    rw [← uIcc_of_le U.time] at hi ⊢
    exact intervalIntegral.continuousOn_primitive_interval hi
  have hc := U.strong.comp ((continuous_snd.prodMk (continuous_const (y := b))).prodMk
    ((hf.domRestrict.comp continuous_snd).sub (hf.domRestrict.comp continuous_fst)))
  refine hc.congr ?_
  rintro ⟨s,t⟩
  change U.op t b (f t - f s) = _
  rw [integral_rebase hu hg s t b]
  apply congrArg
  exact sub_eq_iff_eq_add'.mpr
    (intervalIntegral.integral_add_adjacent_intervals (between_int hi b s) (between_int hi s t)).symm

def data (hu : U.Transport) (x : E) (hg : IntegrableOn g (Icc 0 S)) : C(I × I,E) :=
  ⟨fun p => U.op p.2 p.1 x + ∫ r in (p.1:ℝ)..(p.2:ℝ), source U g p.2 r,
    (U.strong.comp ((continuous_snd.prodMk continuous_fst).prodMk
      continuous_const)).add (integral_continuous hu hg)⟩

end SingleControl.HigherEuler
