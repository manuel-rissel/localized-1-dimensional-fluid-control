module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusCriterion.Local

/-! # The orthogonal complement of the generated curls -/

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

open Periodization (cell shift periodize isCompact_cell)
open AdjointScalar (curl mean scalars velocity curl_velocity mean_curl)

private def square := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1
private theorem square_le : square ⊆ cell 1 :=
  fun _ h => ⟨⟨h.1.1.le,h.2.1.le⟩,⟨h.1.2.le,h.2.2.le⟩⟩

private theorem test_periodize {g : (ℝ × ℝ) → ℝ} (hs : tsupport g ⊆ square) :
    EqOn (periodize 1 g) g (cell 1) := by
  intro x hx
  unfold periodize
  rw [finsum_eq_single (fun n : Periodization.Lattice => g (x + shift 1 n)) 0]
  · simp
  intro n hn
  by_contra hh
  have hr := hs (subset_tsupport _ hh)
  rcases hr with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  apply hn
  apply Periodization.shift_index_zero_of_norm_lt zero_lt_one
  rw [Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_lt,abs_lt]
  change 0 < x.1 + _ at h₁
  change x.1 + _ < 1 at h₂
  change 0 < x.2 + _ at h₃
  change x.2 + _ < 1 at h₄
  have h : 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 ≤ 1 ∧ x.2 ≤ 1 := ⟨hx.1.1,hx.1.2,hx.2⟩
  constructor <;> constructor <;> linarith

/-- The L² orthogonality condition is written on the normalized cell.
Smooth periodic tests already determine a locally integrable function. -/
theorem constant_of_biot {ψ : (ℝ × ℝ) → ℝ} (hψ : IntegrableOn ψ (cell 1))
    (h : ∀ f : scalars, (∫ p in cell 1, ψ p * (curl (velocity f)).val p) = 0) :
    ∀ᵐ p ∂volume.restrict (cell 1), ψ p = ∫ q in cell 1, ψ q := by
  let c := ∫ q in cell 1, ψ q
  have ho : IsOpen square := isOpen_Ioo.prod isOpen_Ioo
  have hi : IntegrableOn (fun p => ψ p - c) (cell 1) :=
    hψ.sub (integrableOn_const (isCompact_cell 1).measure_lt_top.ne)
  have hz : ∀ᵐ p, p ∈ square → ψ p - c = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hi.mono_set square_le).locallyIntegrableOn
    intro g hg hc hs
    let f : scalars := ⟨periodize 1 g,Periodization.contDiff_periodize zero_lt_one hc hg,
      Periodization.periodize_shift 1 g⟩
    have he := h f
    simp only [curl_velocity,mul_sub] at he
    rw [integral_sub (hψ.mul_continuousOn f.property.1.continuous.continuousOn (isCompact_cell 1))
      (hψ.mul_const _),integral_mul_const] at he
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cell 1)]
    · calc
        _ = ∫ p in cell 1, ψ p * f.val p - f.val p * c := by
          apply setIntegral_congr_fun measurableSet_Icc
          intro p hp
          have hpe : f.val p = g p := test_periodize hs hp
          simp only [hpe,smul_eq_mul]
          ring
        _ = 0 := by
          rw [integral_sub (hψ.mul_continuousOn f.property.1.continuous.continuousOn (isCompact_cell 1))
            ((f.property.1.continuous.continuousOn.integrableOn_compact (isCompact_cell 1)).mul_const _),
            integral_mul_const,mul_comm _ c]
          exact he
    · intro p hp
      rw [show g p = 0 from by by_contra hn; exact hp (square_le (hs (subset_tsupport _ hn))),
        zero_smul]
  have he : (volume : Measure (ℝ × ℝ)).restrict square = volume.restrict (cell 1) := by
    rw [square,Periodization.cell,show (0:ℝ × ℝ) = (0,0) from rfl,Icc_prod_eq,
      Measure.volume_eq_prod,← Measure.prod_restrict,← Measure.prod_restrict,
      Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (0:ℝ)) (b := 1))]
  change ∀ᵐ p ∂volume.restrict (cell 1), ψ p = c
  rw [← he]
  exact (ae_restrict_iff' ho.measurableSet).mpr (hz.mono fun _ hh hp => sub_eq_zero.mp (hh hp))

open LocalTorusForcing (toTorus)

/-- The periodic curl annihilator criterion. Orthogonality to even just the smooth available curls
forces constancy almost everywhere. We allow integrable annihilators,
a class containing the L² ones on the unit cell. -/
theorem periodic_curl_annihilator {A : Submodule ℝ H1} (hc : IsClosed (A : Set H1)) (hr : Returns A)
    (hz : ∀ v : SmoothField, realize 1 v ∈ A → physicalMean v = 0)
    {z : ℝ × ℝ} {r : ℝ} (hp : 0 < r)
    (hl : ∀ u : SmoothField, u ∈ solenoidalFields →
      supportedIn u (toTorus '' disk z r) → realize 1 (B u) ∈ A)
    {ψ : (ℝ × ℝ) → ℝ} (hψ : IntegrableOn ψ (cell 1)) :
    (∀ v : SmoothField, v ∈ solenoidalFields → realize 1 v ∈ A →
      (∫ p in cell 1, ψ p * (curl v).val p) = 0) ↔
      ∃ c : ℝ, ∀ᵐ p ∂volume.restrict (cell 1), ψ p = c := by
  constructor
  · intro h
    obtain ⟨O,ho,hn,hO⟩ := local_sources hc hr hz (z := z) hp hl
    exact ⟨_,constant_of_biot hψ (fun f => h _ (AdjointScalar.velocity_div f)
      (AdjointPropagation.biot_mem hc (preserves hr hz) hz ho hn hO f))⟩
  · rintro ⟨c,hc'⟩ v _ _
    calc
      _ = ∫ p in cell 1, c * (curl v).val p :=
        integral_congr_ae (hc'.mono fun _ he => congrArg (· * _) he)
      _ = 0 := by rw [integral_const_mul,show (∫ p in cell 1, (curl v).val p) = 0 from mean_curl v,
        mul_zero]

end Planar.TorusCriterion
