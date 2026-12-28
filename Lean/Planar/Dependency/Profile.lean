module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Field
public import Planar.Overlap.Limit

/-!
# The physical summands of (2.1) for the three-vortex construction

Here b = a/10 is the actual cutoff radius of the middle vortex.
Its closed support meets the circle of radius b. When an open disk is
required to contain the whole support, we use the larger radius a/8.
Neither the field nor either rotation core is changed by this enlargement.
-/
@[expose] public noncomputable section
namespace Planar.Dependency
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial FlowAnalysis.Cutoff
open ControlFoundations.RadialCutoffs (χ χ_zero)
open Profile (atCentre coreCut)
open scoped Topology
set_option maxHeartbeats 1100000

def outer (a : ℝ) := atCentre (coreCut (2*a) (5*a/2)) 0
def middle (a : ℝ) := atCentre (coreCut (a/20) (a/10)) (Profile.c a)
def seed (a : ℝ) := atCentre (seedCoefficient (a/1000)) (Profile.p a)

theorem raw_sum (a : ℝ) :
    Profile.raw a 0 = outer a + middle a + seed a := by
  funext x
  simp only [Profile.raw,outer,middle,seed,Pi.add_apply,zero_add,add_assoc]

theorem raw_translate (a : ℝ) (z x : Plane) :
    Profile.raw a z x = Profile.raw a 0 (x-z) := by
  simp only [Profile.raw,atCentre,zero_add,← sub_eq_add_neg,sub_zero,sub_add_eq_sub_sub]

/-- The mixed stress in the shrinking lens argument is formed from two actual translates
of the third summand of the bounded-domain profile. -/
theorem mixed_seed (a t : ℝ) (n y x : Plane) (j : Overlap.Entry) :
    Overlap.mixed (a/1000) n t j (x-y) = FlowAnalysis.LensRotation.mixedEntry j
      (seed a (x - (y + t • n) + Profile.p a))
      (seed a (x - (y - t • n) + Profile.p a)) := by
  rw [Overlap.mixed_translated]
  simp only [seed,atCentre,← sub_eq_add_neg,add_sub_cancel_right]
  rfl

theorem seed_ne_zero {a : ℝ} (ha : 0 < a) : seed a ≠ 0 := by
  let d := a/2000
  have hd : 0 < d := by unfold d; positivity
  have hs : 0 < seedCoefficient (a/1000) (d^2) :=
    seedCoefficient_pos (pow_lt_pow_left₀ (by unfold d; linarith) hd.le (by decide))
  intro he
  have h := congrArg Prod.snd (congrFun he ((d,0) + Profile.p a))
  simp only [seed,atCentre,← sub_eq_add_neg,add_sub_cancel_right,Profile.spin,Profile.sq,
    Pi.zero_apply,Prod.snd_zero,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,zero_pow,
    add_zero] at h
  exact (mul_pos hs hd).ne' h

variable {a : ℝ}

theorem middle_support (ha : 0 < a) :
    tsupport (middle a) ⊆ {x | Profile.sq (x-Profile.c a) ≤ (a/10)^2} := by
  apply closure_minimal
  · intro x hx
    have h : Profile.sq (x-Profile.c a) < (a/10)^2 := by
      by_contra! h
      have hh : coreCut (a/20) (a/10) (Profile.sq (x-Profile.c a)) = 0 := by
        apply χ_zero
        simpa only [Real.sqrt_sq (by positivity : 0 ≤ a/10)] using Real.sqrt_le_sqrt h
      exact hx (by simp [middle,atCentre,Profile.spin,← sub_eq_add_neg,hh])
    exact h.le
  · apply isClosed_le _ continuous_const
    unfold Profile.sq
    fun_prop

/-- The topological support reaches the actual cutoff circle. -/
theorem middle_rim (ha : 0 < a) :
    (a/10,0) + Profile.c a ∈ tsupport (middle a) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ := min (a/20) (ε/2)
  let r := a/10-δ
  have hd : 0 < δ := lt_min (by positivity) (by positivity)
  have hr : 0 < r := by unfold r; linarith [show δ ≤ a/20 from min_le_left _ _]
  have he : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  refine ⟨(r,0) + Profile.c a,?_,?_⟩
  · have hχ : 0 < coreCut (a/20) (a/10) (r^2) := by
      rw [coreCut,Real.sqrt_sq hr.le,χ]
      have hp := theta_pos (show 0 < a/10-r by unfold r; linarith)
      exact div_pos hp (add_pos_of_pos_of_nonneg hp (theta_nonneg _))
    intro hz
    have h := congrArg Prod.snd hz
    simp only [middle,atCentre,← sub_eq_add_neg,add_sub_cancel_right,Profile.spin,Profile.sq,
      Prod.snd_zero,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,zero_pow,add_zero] at h
    exact (mul_pos hχ hr).ne' h
  · rw [dist_eq_norm,add_sub_add_right_eq_sub]
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,Real.norm_eq_abs,abs_zero,
      show a/10-r = δ by unfold r; ring,abs_of_pos hd,max_eq_left hd.le,he]

theorem middle_needs_larger_disk (ha : 0 < a) :
    ¬ tsupport (middle a) ⊆ {x | Profile.sq (x-Profile.c a) < (a/10)^2} := by
  intro hh
  have h := hh (middle_rim ha)
  simp [Profile.sq] at h

theorem middle_inside (ha : 0 < a) :
    tsupport (middle a) ⊆ {x | Profile.sq (x-Profile.c a) < (a/8)^2} := by
  intro x hx
  exact lt_of_le_of_lt (show Profile.sq (x-Profile.c a) ≤ (a/10)^2 from middle_support ha hx)
    (pow_lt_pow_left₀ (by linarith) (by positivity) (by decide))

end Planar.Dependency
