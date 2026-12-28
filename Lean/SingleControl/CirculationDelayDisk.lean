module
public import SingleControl.UnitRegion
public import Planar.AngularExample.Axial
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # Solid rotation and smooth interior truncations on the unit disk -/

@[expose] public noncomputable section
namespace SingleControl.CirculationDelay
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open LocalizedBoundary.HalfPlane (plane)
open Planar Planar.Interior Planar.Interior.AngularExample
open ControlFoundations.RadialCutoffs (χ χ_smooth χ_one χ_zero)
open SingleControl.Chart (disk disk_domain)
open scoped Topology InnerProductSpace ContDiff

def core (n : ℕ) : ℝ := 1 - 2 / (n : ℝ)

def rim (n : ℕ) : ℝ := 1 - 1 / (n : ℝ)

def cutoff (n : ℕ) := χ (core n) (rim n)

def IsCutoff (n : ℕ) (c : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ c ∧ (∀ r, c r ∈ Icc (0 : ℝ) 1) ∧
    (∀ r, r ≤ core n → c r = 1) ∧ (∀ r, rim n ≤ r → c r = 0)

def solid : X disk := angularVelocity disk_domain

def truncated (n : ℕ) : X disk :=
  Shifts.vortex disk_domain (Shifts.coreStream (core n) (rim n)) 0

def spin (n : ℕ) := Profile.atCentre (Profile.coreCut (core n) (rim n)) (0 : Plane)

variable {n : ℕ}

theorem radii (hn : 3 ≤ n) : 0 < core n ∧ core n < rim n ∧ rim n < 1 := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  unfold core rim
  exact ⟨sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith)),
    sub_lt_sub_left (div_lt_div_of_pos_right (by norm_num) hp) _,
    sub_lt_self _ (by positivity)⟩

theorem cutoff_spec (hn : 3 ≤ n) : IsCutoff n (cutoff n) := by
  have h := (radii hn).2.1
  refine ⟨χ_smooth h,?_,fun _ => χ_one h,fun _ => χ_zero⟩
  intro r
  have hl := FlowAnalysis.Cutoff.theta_nonneg (rim n - r)
  have hr := FlowAnalysis.Cutoff.theta_nonneg (r - core n)
  exact ⟨div_nonneg hl (add_nonneg hl hr),
    div_le_one_of_le₀ (le_add_of_nonneg_right hr) (add_nonneg hl hr)⟩

theorem disk_eq : disk = Shifts.disk 0 1 := by
  rw [Shifts.disk_eq,map_zero,abs_one]
  rfl

theorem supported (hn : 3 ≤ n) : TwoDisk.Supported disk (spin n) := by
  obtain ⟨ha,hab,hb⟩ := radii hn
  rw [disk_eq]
  exact circular (Profile.smooth_core ha hab) (ha.trans hab)
    (core_off _ (ha.trans hab)) (closed_inside _ (ha.trans hab) hb)

theorem spin_formula (n : ℕ) (x : Plane) :
    vectorEquiv (spin n x) = cutoff n ‖plane.symm x‖ • axisField 0 x := by
  have hs : Profile.sq x = ‖plane.symm x‖^2 := by
    simpa using Shifts.sq_dist x 0
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [spin,Profile.atCentre,Profile.spin,Profile.coreCut,cutoff,axisField,
      hs,Real.sqrt_sq (norm_nonneg _),vectorEquiv_apply,vector]

theorem solid_field : ContDiff ℝ ∞ (axisField 0) ∧ ∀ x, Spatial.divergence (axisField 0) x = 0 := by
  let J := turn.comp vectorEquiv.toContinuousLinearMap
  have he : axisField 0 = ⇑J := funext fun x => by simp [axisField,J]
  rw [he]
  refine ⟨J.contDiff,fun x => ?_⟩
  simp [Spatial.divergence,Fin.sum_univ_two,ContinuousLinearMap.fderiv,J,axis,
    vectorEquiv_apply,vector]

theorem solid_norm (x : Plane) : ‖axisField 0 x‖ = ‖plane.symm x‖ := by
  rw [axisField,Arc.turn_norm,sub_zero]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  simpa [Profile.sq,vectorEquiv_apply,vector] using Shifts.sq_dist x 0

theorem wall (hn : 3 ≤ n) {x : Plane} (hx : x ∈ frontier disk) :
    vectorEquiv (spin n x) = 0 ∧ axisField 0 x = turn (vectorEquiv x) ∧
      ‖axisField 0 x‖ = 1 := by
  have he := (Chart.disk_wall x).mp hx
  rw [spin_formula,he,(cutoff_spec hn).2.2.2 _ (radii hn).2.2.le,zero_smul,solid_norm,he]
  simp [axisField]

theorem solid_value :
    ⇑(val disk solid) =ᵐ[volume.restrict disk] axisField 0 :=
  axial_value disk_domain ⟨1,one_pos,disk_eq⟩

theorem truncated_value (hn : 3 ≤ n) :
    ⇑(val disk (truncated n)) =ᵐ[volume.restrict disk] vectorEquiv ∘ spin n := by
  obtain ⟨ha,hab,hb⟩ := radii hn
  apply Shifts.core_ae disk_domain ha hab
  intro x hx
  rw [disk_eq, Shifts.mem_disk one_pos]
  exact (Shifts.move_radius (ha.trans hab) (Shifts.core_radius _ (ha.trans hab)) hx).trans_lt hb

theorem truncated_circulation (hn : 3 ≤ n) : circulation (truncated n) = 0 :=
  (jet_moments disk_domain (supported hn) (truncated_value hn)).1

/-- The same construction works for every smooth radial cutoff in the indicated range. -/
theorem radial_jet (hn : 3 ≤ n) {c : ℝ → ℝ} (hc : IsCutoff n c) :
    ∃ w : X disk, circulation w = 0 ∧
      ⇑(val disk w) =ᵐ[volume.restrict disk] fun x => c ‖plane.symm x‖ • axisField 0 x := by
  obtain ⟨ha,hab,hb⟩ := radii hn
  let g := c ∘ Real.sqrt
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t = 0
    · subst t
      apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds (sq_pos_of_pos ha)] with s hs
      exact hc.2.2.1 _ (Real.sqrt_le_iff.mpr ⟨ha.le,hs.le⟩)
    · exact hc.1.contDiffAt.comp t (Real.contDiffAt_sqrt ht)
  have ht : TwoDisk.Supported disk (Profile.atCentre g 0) := by
    rw [disk_eq]
    apply circular hg (ha.trans hab) _ (closed_inside _ (ha.trans hab) hb)
    intro t ht
    apply hc.2.2.2
    simpa only [Real.sqrt_sq (ha.trans hab).le] using Real.sqrt_le_sqrt ht
  obtain ⟨w,hw,_⟩ := ht.jet disk_domain
  refine ⟨w,(jet_moments disk_domain ht hw).1,hw.trans (Eventually.of_forall fun x => ?_)⟩
  have hs : Profile.sq x = ‖plane.symm x‖^2 := by simpa using Shifts.sq_dist x 0
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Profile.atCentre,Profile.spin,g,axisField,hs,Real.sqrt_sq (norm_nonneg _),
    vectorEquiv_apply,vector]

theorem area {r : ℝ} (hr : 0 < r) :
    volume.real (Shifts.disk 0 r) = Real.pi * r^2 := by
  have h : MeasurePreserving plane.symm :=
    Complex.volume_preserving_equiv_real_prod.symm
  rw [measureReal_def,Shifts.disk_eq,abs_of_pos hr,
    h.measure_preimage measurableSet_ball.nullMeasurableSet,
    Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le,
    ENNReal.coe_toReal,NNReal.coe_real_pi,mul_comm]

theorem disk_area : volume.real disk = Real.pi := by rw [disk_eq,area one_pos,one_pow,mul_one]

theorem solid_circulation : circulation solid = 2 * Real.pi := by
  have h : ⇑(curl disk solid) =ᵐ[volume.restrict disk] fun _ => (2 : ℝ) := by
    rw [solid,axial_curl]
    filter_upwards [Lp.coeFn_smul (2 : ℝ) (mass.scalar disk_domain),
      mass.coe_scalar disk_domain] with x hx hm
    rw [hx,Pi.smul_apply,smul_eq_mul,hm,mass_eq,mul_one]
  rw [circulation,integral_congr_ae h,setIntegral_const,disk_area,smul_eq_mul,mul_comm]

end SingleControl.CirculationDelay
