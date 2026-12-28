module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalActuatorCoefficients
public import FlowAnalysis.ConstructedSmoothEvolution

/-!
# Smooth temporal controls in a prescribed pair of spatial profiles

Solving the equation with the actual linear combination of the two
profiles gives a single smooth arc. The extension by clamping the time
variable agrees with the same force on the whole real line, since the
coefficients vanish near both ends of the interval.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SmoothTrajectory
open Set FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalStress
open PhysicalControlReachability PhysicalActuatorCoefficients PhysicalControlWords
open PhysicalForcedReference

abbrev Plane := ℝ × ℝ

def family (g : Fin 2 → SmoothField) (d : ℝ → Fin 2 → ℝ)
    (hd : ContDiff ℝ (⊤ : ℕ∞) d) : CanonicalLinearizedProjection.Family where
  value t p := ((∑ i, d t i • g i : SmoothField) : Plane → Plane) p
  periodic t := periodic _
  smooth := by
    simp only [Fin.sum_univ_two]
    change ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane =>
      d q.1 0 • (g 0 : Plane → Plane) q.2 + d q.1 1 • (g 1 : Plane → Plane) q.2)
    exact (((contDiff_pi.mp hd 0).comp contDiff_fst).fun_smul
      ((smooth (g 0)).comp contDiff_snd)).add
      (((contDiff_pi.mp hd 1).comp contDiff_fst).fun_smul
        ((smooth (g 1)).comp contDiff_snd))

theorem clamp_coeff {T : ℝ} (hT : 0 < T) (d : ℝ → Fin 2 → ℝ)
    (hs : tsupport d ⊆ Ioo 0 T) (t : ℝ) : d (clamp T t) = d t := by
  have h : ∀ s, s ∉ Ioo 0 T → d s = 0 :=
    fun s hn => by_contra fun hne => hn (hs (subset_tsupport d hne))
  by_cases ht : t ∈ Icc 0 T
  · rw [clamp_eq ht]
  rw [h t (fun h' => ht (Ioo_subset_Icc_self h'))]
  apply h
  rcases (show t < 0 ∨ T < t from by
    by_contra! h
    exact ht h) with hl | hr
  · rw [clamp, min_eq_left (hl.trans hT).le, max_eq_left hl.le]
    simp
  · rw [clamp, min_eq_right hr.le, max_eq_right hT.le]
    simp

theorem exists_trajectory (m : ℕ) (g : Fin 2 → SmoothField) {ν T : ℝ}
    (hν : 0 < ν) (hT : 0 < T) (v : SmoothField)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0)
    (d : ℝ → Fin 2 → ℝ) (hd : ContDiff ℝ (⊤ : ℕ∞) d)
    (hs : tsupport d ⊆ Ioo 0 T) :
    ∃ y : Sobolev (m : ℝ), ∃ w : Trajectory m ν (physicalSpan g) T (realize m v) y,
      ∀ t, w.force t = ∑ i, d t i • g i := by
  let F := family g d hd
  let D := ConstructedSmoothEvolution.smoothForce ν hν
  let a : Arc m ν (physicalSpan g) T (realize m v) (realize m (D.curve v F T)) :=
    { duration_nonneg := hT.le
      state := D.curve v F
      force := field F
      state_continuous := fun t ht =>
        (D.hasDerivAt v hv F m t ht.1).continuousAt.continuousWithinAt
      force_continuous := (field_contDiff F m).continuous.continuousOn
      state_divergence := fun t ht => D.divergence v hv F t ht.1
      force_mem := by
        intro t _
        change (∑ i, d t i • g i) ∈ physicalSpan g
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
      equation := fun t ht => D.hasDerivAt v hv F m t ht.1.le
      initial := by rw [D.initial]
      terminal := rfl }
  refine ⟨_,ofArc a,?_⟩
  intro t
  change (∑ i, d (clamp T t) i • g i) = _
  rw [clamp_coeff hT d hs]

end ControlFoundations.SmoothTrajectory
