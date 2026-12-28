module
public import SingleControl.ForceFloorWind
public import Boundary.FastFlux

/-! # Reversing a freely decaying vorticity and its flux -/

@[expose] public noncomputable section
namespace SingleControl.ForceFloor
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

def rev {E : Type*} (T : ℝ) (f : ℝ → E) (t : ℝ) : E := f (T-t)

theorem rev_preserving : MeasurePreserving (fun t => T-t) τ τ := by
  have he : (fun t => T-t) ⁻¹' Icc 0 T = Icc 0 T := by
    ext t
    simp only [mem_preimage,mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith
  have h := (volume.measurePreserving_sub_left T).restrict_preimage
    (measurableSet_Icc (a := (0:ℝ)) (b := T))
  rw [he] at h
  exact h

theorem rev_mem {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (h : MemLp f 2 τ) :
    MemLp (rev T f) 2 τ :=
  h.comp_measurePreserving rev_preserving

theorem rev_integral (hT : 0 ≤ T) (f : ℝ → ℝ) :
    (∫ t, f (T-t) ∂τ) = ∫ t, f t ∂τ := by
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]

theorem rev_continuous {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    (h : ContinuousOn f (Icc 0 T)) : ContinuousOn (rev T f) (Icc 0 T) := by
  apply h.comp (continuous_const.sub continuous_id).continuousOn
  intro t ht
  exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

theorem graph_smul {z : Scalar Ω} {G : H Ω} (hg : DirichletGraph z G) (c : ℝ) :
    DirichletGraph (c • z) (c • G) := by
  obtain ⟨q,hq,hg⟩ := hg
  exact ⟨fun n => c • q n, hq.const_smul c,
    (hg.const_smul c).congr (fun n => (map_smul _ _ _).symm)⟩

theorem rev_flux {z : ℝ → Scalar Ω} {A : ℝ → H Ω} (h : WeakFlux T z A)
    (ha : MemLp A 2 τ) : WeakFlux T (rev T z) (-(rev T A)) := by
  intro q t ht
  have hT := ht.1.trans ht.2
  have hs : T-t ∈ Icc 0 T := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hi {a b : ℝ} (ha' : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
      IntervalIntegrable A volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (IntegrableOn.mono_set (t := Icc 0 T) (ha.integrable (by norm_num)) (Icc_subset_Icc ha' hb))
  simp only [rev,Pi.neg_apply,sub_zero, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left]
  have e := intervalIntegral.integral_add_adjacent_intervals (hi le_rfl hs.1 hs.2)
    (hi hs.1 hs.2 le_rfl)
  rw [show z (T-t) - z T = (z (T-t) - z 0) - (z T - z 0) by abel, inner_sub_right,
    h q (T-t) hs,h q T (right_mem_Icc.mpr hT),← e,inner_add_right,inner_neg_right]
  abel

def kick (ν T c : ℝ) (G : ℝ → H Ω) (t : ℝ) :=
  (-2*ν*c) • turnField Ω (G (T-t))

theorem kick_turn (ν T c : ℝ) (G : ℝ → H Ω) (t : ℝ) :
    turnField Ω (kick ν T c G t) = (2*ν*c) • G (T-t) := by
  rw [kick,map_smul,TwoLift.turn_twice,neg_mul,neg_mul,neg_smul,smul_neg,neg_neg]

theorem kick_mem {G : ℝ → H Ω} (hg : MemLp G 2 τ) (ν c : ℝ) :
    MemLp (kick ν T c G) 2 τ :=
  ((rev_mem hg).continuousLinearMap_comp (turnField Ω)).const_smul (-2*ν*c)

theorem kick_integral (hT : 0 ≤ T) (ν c : ℝ) (G : ℝ → H Ω) :
    (∫ t, ‖kick ν T c G t‖^2 ∂τ) = (2*ν*c)^2 * ∫ t, ‖G t‖^2 ∂τ := by
  simp only [kick,norm_smul,turnField_norm,mul_pow,Real.norm_eq_abs,sq_abs,neg_mul,neg_sq]
  rw [integral_const_mul,rev_integral hT (fun t => ‖G t‖^2)]

end SingleControl.ForceFloor
