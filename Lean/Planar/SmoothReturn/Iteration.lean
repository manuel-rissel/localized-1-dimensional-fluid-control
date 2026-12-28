module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.SmoothReturn.Run

/-! # A Volterra inequality for each order of differentiation -/

@[expose] public noncomputable section
namespace Planar.Interior.SmoothReturn
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage Shifts
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
local notation "μΩ" => volume.restrict Ω
variable {r t s S : ℝ} {x y z : Plane} {ρ g f : Plane → ℝ} {u v : Plane → Plane}
  {D A B : Set Plane} {dom : Domain Ω Γ}

variable {w ξ : ℝ → Plane → ℝ} {U : ℝ → Plane → Plane}
  {n : ℕ} {a b C : ℝ}

open SmoothFlow
variable {Z : VectorField (ℝ × Plane)} {Y : Motion Ω} {W : Data Ω}

namespace Run
variable (R : Run dom Y s S)

theorem base_bound (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc s S, ∀ x, Through n ((R.term 0).f t) x M := by
  have h : ContDiff ℝ ∞ (fun p : Plane × ℝ => (R.term 0).f p.2 p.1) :=
    (R.term 0).smooth.comp (contDiff_snd.prodMk contDiff_fst)
  obtain ⟨M,hM,hm⟩ := section_uniform h R.region (isCompact_Icc (a := s) (b := S)) n
  have h₀ := zero_le_one.trans hM
  refine ⟨M,h₀,fun t ht x => ?_⟩
  by_cases hx : x ∈ R.K
  · exact hm _ hx t ht
  · exact Through.off (fun h => hx (R.support 0 ht h)) h₀

/-- At a fixed derivative order the propagation constant is independent of both
times and of the term index. -/
theorem transport_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Packet, ∀ r ∈ Icc s S, ∀ t ∈ Icc s S, ∀ {a : ℝ},
      (∀ x, Through n (P.f r) x a) → ∀ x ∈ R.K, Through n
        (fun y => (source dom R.weight R.G P).f r (motionMap R.Z r t y)) x (C*a) := by
  obtain ⟨L,hL,hl⟩ := source_estimate dom R.weight R.G R.compact R.forcing n
  have h : ContDiff ℝ ∞ (fun p : Plane × ℝ × ℝ => motionMap R.Z p.2.1 p.2.2 p.1) :=
    (smooth_path R.Z).comp (contDiff_snd.fst.prodMk (contDiff_snd.snd.prodMk contDiff_fst))
  have hI : IsCompact (Icc s S) := isCompact_Icc
  obtain ⟨B,hB,hb⟩ := section_uniform h R.region (hI.prod hI) n
  have h₀ := zero_le_one.trans hB
  refine ⟨(n.factorial : ℝ) * B^n * L,by positivity,?_⟩
  intro P r hr t ht a ha x hx
  rw [mul_assoc _ L a]
  exact Through.comp ((source dom R.weight R.G P).slice r)
    (smooth_slice (WallFlow.smooth_map R.Z r) t) (hl P r (R.time hr) ha _)
    (hb x hx (r,t) ⟨hr,ht⟩) hB

theorem step_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (t : ℝ), t ∈ Icc s S → ∀ A : ℝ → ℝ,
      Continuous A → (∀ r ∈ Icc s t, ∀ x, Through n ((R.term m).f r) x (A r)) →
      ∀ x, Through n ((R.term (m+1)).f t) x (∫ r in s..t, C * A r) := by
  obtain ⟨C,hC,hc⟩ := R.transport_bound n
  refine ⟨C,hC,?_⟩
  intro m t ht A ha hb x
  rw [intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc]
  by_cases hx : x ∈ R.K
  · let P := source dom R.weight R.G (R.term m)
    have he : (R.term (m+1)).f t = fun y =>
        ∫ r in Icc s t, P.f r (motionMap R.Z r t y) := by
      funext y
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1]
      rfl
    rw [he]
    have hh : ContDiff ℝ ∞ (fun p : Plane × ℝ => P.f p.2 (motionMap R.Z p.2 t p.1)) :=
      (along_smooth R.Z P).comp (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst))
    intro j hj
    exact integral_bound isCompact_Icc hh
      (continuous_const.mul ha |>.continuousOn.integrableOn_compact isCompact_Icc)
      (fun r hr => hc _ r ⟨hr.1,hr.2.trans ht.2⟩ t ht (hb _ hr) x hx j hj)
  · exact Through.off (fun h => hx (R.support _ ht h)) (setIntegral_nonneg
      measurableSet_Icc (fun r hr => mul_nonneg hC (hb r hr x).nonneg))

end Run

end Planar.Interior.SmoothReturn
