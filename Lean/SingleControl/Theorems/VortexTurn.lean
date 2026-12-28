module
public import SingleControl.Theorems.VortexGeometry
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The first half-turn in §5 -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Vortex
open Set Metric LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Dependency Planar.Interior.Shifts Planar.Interior.TwoDisk
open SingleControl.Interior
open scoped ComplexConjugate
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm

variable {a : ℝ} {A M C : Plane → Plane} {x : Plane}

/-- The copy after rotation of the two smaller vortices about the origin. -/
def turned (A M C : Plane → Plane) := A + rotate 0 (-1) (M+C)

/-- The rotation increment contains no contribution from the largest vortex. -/
def increment (M C : Plane → Plane) := rotate 0 (-1) (M+C) - (M+C)

theorem difference (A M C : Plane → Plane) :
    turned A M C - (A+M+C) = increment M C := by
  rw [turned,increment,add_assoc,add_sub_add_left_eq_sub]

theorem half_apply (V : Plane → Plane) (x : Plane) : rotate 0 (-1) V x = -V (-x) := by
  simp only [rotate,pivot,spin_eq,map_neg,map_one,map_zero,sub_zero,zero_add,neg_one_mul,
    ContinuousLinearEquiv.apply_symm_apply]

variable (h : Setup (disk 0 (3*a)) a (Centres.p a) (a/8) (a/20) (2*a) 1 1 A M C)
include h

theorem half_disjoint : Disjoint (tsupport (M+C)) (tsupport (rotate 0 (-1) (M+C))) := by
  obtain ⟨ℓ,hℓ⟩ := h.geo.half
  have hpos (y : Plane) (hy : y ∈ tsupport (M+C)) : 0 < ℓ (ℭ y) := by
    apply (hℓ _ _).2
    rcases tsupport_add M C hy with hy'|hy'
    · exact .inl (mem_closedBall.mpr (by rw [dist_eq_norm]
                                         exact ((mem_center h.geo.positive).mp (h.middle.inside hy')).le))
    · exact .inr (mem_closedBall.mpr (by rw [dist_eq_norm]
                                         exact ((mem_center h.geo.positive).mp (h.smallB.inside hy')).le))
  refine Set.disjoint_left.mpr fun y hy hy' => ?_
  have ht := hpos _ (rotate_support hy')
  simp only [code_pivot,map_neg,map_one,Rotations.turn,sub_zero,neg_one_mul,zero_add] at ht
  linarith [hpos y hy]

theorem pair_ne_zero : M+C ≠ 0 := by
  have hb := h.geo.positive
  have hd : Disjoint (tsupport C) (tsupport M) :=
    (disjoint_disks hb hb (show a/8+a/8 ≤ ‖Centres.p a-a‖ by
      linarith [h.geo.separation])).mono h.smallB.inside h.middle.inside
  intro e
  apply h.nonzero
  funext y
  by_cases hy : y ∈ tsupport C
  · have hc := congrFun e y
    rwa [Pi.add_apply,image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp hd hy),zero_add] at hc
  exact image_eq_zero_of_notMem_tsupport hy

theorem increment_ne_zero : increment M C ≠ 0 := by
  intro e
  have he := sub_eq_zero.mp e
  have hd := half_disjoint h
  rw [he] at hd
  apply pair_ne_zero h
  funext y
  exact image_eq_zero_of_notMem_tsupport (fun hy => Set.disjoint_left.mp hd hy hy)

/-- Both inner supports are strictly inside the inner circle of the annulus. -/
theorem pair_inside : tsupport (M+C) ⊆ disk 0 (3*a/2) := by
  have ha : 0 < a := by linarith [h.geo.positive]
  have inner {d : ℂ} (hd : ‖d‖ = ‖(a:ℂ)‖) : disk (χ d) (a/8) ⊆ disk 0 (3*a/2) := by
    apply subdisk h.geo.positive (by positivity)
    rw [map_zero,dist_zero_right,ContinuousLinearEquiv.symm_apply_apply,hd,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    linarith
  exact (tsupport_add M C).trans (union_subset
    (h.middle.inside.trans (inner rfl)) (h.smallB.inside.trans (inner h.geo.orbit)))

theorem annulus (h₁ : (3*a/2)^2 < Profile.sq x) (h₂ : Profile.sq x < (2*a)^2) :
    (A+M+C) x = J x ∧ increment M C x = 0 := by
  have out {y : Plane} (hy : (3*a/2)^2 < Profile.sq y) : (M+C) y = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun he => ?_
    have hb := pair_inside h he
    change Profile.sq (y-0) < (3*a/2)^2 at hb
    rw [sub_zero] at hb
    exact lt_asymm hy hb
  have hx : x ∈ disk (χ 0) (2*a) := by rw [map_zero]; simpa [disk] using h₂
  have hr := h.rigid hx
  simp only [map_zero,sub_zero,one_smul] at hr
  rw [add_assoc,Pi.add_apply,hr,out h₁,add_zero,increment,Pi.sub_apply,
    half_apply,out (by rwa [sq_neg]),out h₁,neg_zero,sub_zero]
  exact ⟨rfl,rfl⟩

theorem independent : LinearIndependent ℝ ![A+M+C,increment M C] := by
  have ha : 0 < a := by linarith [h.geo.positive]
  let y : Plane := (7*a/4,0)
  have hy : Profile.sq y = (7*a/4)^2 := by simp [Profile.sq,y]
  obtain ⟨hv,hz⟩ := annulus h (x := y)
    (hy.symm ▸ pow_lt_pow_left₀ (by linarith : 3*a/2 < 7*a/4) (by positivity) (by decide))
    (hy.symm ▸ pow_lt_pow_left₀ (by linarith : 7*a/4 < 2*a) (by positivity) (by decide))
  apply linearIndependent_fin2.mpr
  refine ⟨increment_ne_zero h,?_⟩
  intro t e
  change t • increment M C = A+M+C at e
  have he := congrFun e y
  rw [Pi.smul_apply,hz,smul_zero,hv] at he
  exact (show 0 < 7*a/4 by positivity).ne (congrArg Prod.snd he)

/-- The input is only membership of the single profile, not membership of
the two smaller vortices or their sum. -/
theorem rotated_mem {E : Submodule ℝ (Plane → Plane)}
    (hr : Rotates (disk 0 (3*a)) E) (hw : A+M+C ∈ E) :
    turned A M C ∈ E ∧ increment M C ∈ E := by
  have hturn : turned A M C ∈ E :=
    hr h.outer h.first h.geo.large h.inside h.rigid h.rate h.pair h.steady_pair
      ⟨-1,by simp,half_disjoint h⟩ (by rwa [← add_assoc]) (by simp)
  exact ⟨hturn,by rw [← difference A]; exact E.sub_mem hturn hw⟩

end SingleControl.Theorems.Vortex
