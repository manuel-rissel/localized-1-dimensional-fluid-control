module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Dependency.Steadiness
public import Planar.TwoDisk.Pair

/-! # The two-disk geometry of the explicit profile (2.1) -/
@[expose] public noncomputable section
namespace Planar.Dependency
open Set LocalizedBoundary.Spatial Planar.Interior Planar.Interior.Shifts Planar.Interior.TwoDisk
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_zero)
open ControlFoundations.RadialCutoffs (rho_eq_one rho_eq_zero rho_contDiff χ_zero)
open scoped ContDiff
set_option maxHeartbeats 1300000
local notation "χ" => Complex.equivRealProdCLM
variable {a b r R : ℝ} {g : ℝ → ℝ}

private theorem radial_support (z : Plane) (hg : ContDiff ℝ ∞ g)
    (hr : 0 < r) (hR : r < R) (h : ∀ t, r^2 ≤ t → g t = 0) :
    Supported (disk z R) (Profile.atCentre g z) := by
  have hs : tsupport (Profile.atCentre g z) ⊆ {x | Profile.sq (x-z) ≤ r^2} := by
    apply closure_minimal
    · intro x hx
      change Profile.sq (x-z) ≤ r^2
      apply le_of_not_gt
      intro h'
      change r^2 < Profile.sq (x-z) at h'
      exact hx (by simp [Profile.atCentre,Profile.spin,← sub_eq_add_neg,h _ h'.le])
    · apply isClosed_le _ continuous_const
      unfold Profile.sq
      fun_prop
  have hi : tsupport (Profile.atCentre g z) ⊆ disk z R := by
    intro x hx
    exact lt_of_le_of_lt (show Profile.sq (x-z) ≤ r^2 from hs hx)
      (pow_lt_pow_left₀ hR hr.le (by decide))
  refine ⟨Profile.smooth_at hg z,?_,hi,Profile.div_at hg z⟩
  apply HasCompactSupport.of_support_subset_isCompact (K := Metric.closedBall z r)
    (isCompact_closedBall _ _)
  intro x hx
  have hl : (x-z).1^2 + (x-z).2^2 ≤ r^2 := hs (subset_tsupport _ hx)
  rw [Metric.mem_closedBall,dist_eq_norm,norm_prod_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  exact ⟨abs_le_of_sq_le_sq (by linarith [sq_nonneg (x-z).2]) hr.le,
    abs_le_of_sq_le_sq (by linarith [sq_nonneg (x-z).1]) hr.le⟩

private theorem geometry (ha : 0 < a) :
    Geometry a (Centres.p a) (a/8) (a/20) (2*a) := by
  obtain ⟨hR,hb,_,h,_,hd,hh⟩ := three_vortex_geometry ha (by linarith : a/10 ≤ a/8) le_rfl
  exact ⟨hR,hb,h,hd,hh⟩

private theorem inside (ha : 0 < a) : disk (χ 0) (2*a) ⊆ disk 0 (3*a) := by
  rw [map_zero]
  intro x hx
  exact lt_trans (show Profile.sq (x-0) < (2*a)^2 from hx)
    (pow_lt_pow_left₀ (by linarith) (by positivity) (by decide))

private theorem small (ha : 0 < a) :
    Supported (disk (χ (Centres.p a)) (a/20/8)) (seed a) :=
  radial_support (Profile.p a) (seedCoefficient_contDiff _) (by positivity : 0 < a/1000)
    (by linarith : a/1000 < a/20/8) (fun _ ht => seedCoefficient_zero ht)

private theorem core_off (b : ℝ) (hR : 0 < R) (t : ℝ) (ht : R^2 ≤ t) :
    Profile.coreCut b R t = 0 := by
  apply χ_zero
  simpa only [Real.sqrt_sq hR.le] using Real.sqrt_le_sqrt ht

/-- The physical profile satisfies the R/8 support condition. The open
disk of radius a/8 encloses the closed support at the cutoff a/10. -/
theorem physical_setup (ha : 0 < a) :
    Setup (disk 0 (3*a)) a (Centres.p a) (a/8) (a/20) (2*a) 1 1
      (outer a) (middle a) (seed a) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := summands_steady ha
  refine ⟨geometry ha,inside ha,?_,?_,small ha,funext h₁,funext h₂,funext h₃,
    ?_,?_,one_ne_zero,one_ne_zero,seed_ne_zero ha⟩
  · exact radial_support 0 (Profile.smooth_core (by positivity : 0 < 2*a)
      (by linarith : 2*a < 5*a/2)) (by positivity : 0 < 5*a/2) (by linarith)
      (core_off _ (by positivity))
  · exact radial_support (Profile.c a) (Profile.smooth_core (by positivity : 0 < a/20)
      (by linarith : a/20 < a/10)) (by positivity : 0 < a/10) (by linarith)
      (core_off _ (by positivity))
  · intro x hx
    rw [map_zero] at hx
    have h : Profile.sq x < (2*a)^2 := by simpa [disk] using hx
    simp only [map_zero,sub_zero,one_smul]
    exact (rotation_cores ha).1 x h
  · intro x hx
    simp only [one_smul]
    exact (rotation_cores ha).2 x hx

/-- The full setup in the unit chart of the physical torus. Only the
two cutoff functions change, with the exact 2π scaling of cell_physical. -/
theorem cell_setup (ha : 0 < a) :
    Setup (disk 0 (3*a)) a (Centres.p a) (a/8) (a/20) (2*a) 1 1
      (cellOuter a) (cellMiddle a) (seed a) := by
  obtain ⟨_,_,h₃,h₁,h₂⟩ := summands_steady ha
  refine ⟨geometry ha,inside ha,?_,?_,small ha,funext h₁,funext h₂,funext h₃,
    ?_,?_,one_ne_zero,one_ne_zero,seed_ne_zero ha⟩
  · exact radial_support 0 (rho_contDiff true (by positivity : 0 < a/2))
      (by positivity : 0 < 5*a/2) (by linarith) (fun _ h => rho_eq_zero _ (by linarith))
  · exact radial_support (Profile.c a) (rho_contDiff false (by positivity : 0 < a/50))
      (by positivity : 0 < a/10) (by linarith) (fun _ h => rho_eq_zero _ (by linarith))
  · intro x hx
    have hh : Profile.sq (x-0) < (2*a)^2 := by rw [map_zero] at hx; exact hx
    have he := rho_eq_one true (by positivity : 0 < a/2) (q := Profile.sq (x-0))
      (by simp only [ControlFoundations.RadialCutoffs.core,↓reduceIte]; linarith)
    simp only [map_zero,one_smul]
    simp only [cellOuter,Profile.atCentre,Profile.spin,← sub_eq_add_neg,he,Passage.J,
      neg_mul,one_mul]
  · intro x hx
    have hh : Profile.sq (x-Profile.c a) < (a/20)^2 := hx
    have he := rho_eq_one false (by positivity : 0 < a/50) (q := Profile.sq (x-Profile.c a))
      (by simp only [ControlFoundations.RadialCutoffs.core,Bool.false_eq_true,↓reduceIte]; linarith)
    change cellMiddle a x = (1:ℝ) • Passage.J (x-Profile.c a)
    simp only [cellMiddle,Profile.atCentre,Profile.spin,← sub_eq_add_neg,he,Passage.J,
      neg_mul,one_mul,one_smul]

end Planar.Dependency
