module
public import SingleControl.DataForce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The forcing error splits into the reference load and a Volterra term -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology
variable {Ω Γ : Set Plane} {ν K T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

variable {P : Type} [TopologicalSpace P] [CompactSpace P]
    (d : Feedback Ω P) (hT : 0 < T)

def offsetCost (p q : P) (u : C(Icc (0:ℝ) T,Scalar Ω)) (F G : Lp (H Ω) 2 τ) :=
  2 * (2 * ‖F-G‖^2 + 2 * T * dist (corr d hT p u) (corr d hT q u)^2)

theorem feedback_split :
    ∃ D ≥ (0:ℝ), ∀ (p q : P) (u v : C(Icc (0:ℝ) T,Scalar Ω)) (F G : Lp (H Ω) 2 τ),
      ∀ t ∈ Icc 0 T, (∫ s in Ioc 0 t, ‖d.input hT F p u s - d.input hT G q v s‖^2) ≤
        offsetCost d hT p q v F G +
          D * ∫ s in Ioc 0 t, ‖u (projIcc _ _ hT.le s) - v (projIcc _ _ hT.le s)‖^2 := by
  obtain ⟨D,hd,h⟩ := d.difference hT 0
  refine ⟨2*D,by positivity,?_⟩
  intro p q u v F G t ht
  have hs : Ioc (0:ℝ) t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  let X := d.input hT F p u
  let Y := d.input hT F p v
  let Z := d.input hT G q v
  have hm (r : P) (a) (H : Lp (H Ω) 2 τ) :=
    (d.input_mem hT _ (Lp.memLp H) r a).mono_measure (Measure.restrict_mono_set _ hs)
  have hy : IntegrableOn (fun s => ‖Y s-Z s‖^2) (Ioc 0 t) :=
    ((hm p v F).sub (hm q v G)).integrable_norm_pow (by norm_num)
  have hx : IntegrableOn (fun s => ‖X s-Y s‖^2) (Ioc 0 t) :=
    ((hm p u F).sub (hm p v F)).integrable_norm_pow (by norm_num)
  have hb : (∫ s in Ioc 0 t, ‖X s - Y s‖^2) ≤
      D * ∫ s in Ioc 0 t, ‖u (projIcc _ _ hT.le s) - v (projIcc _ _ hT.le s)‖^2 := by
    simpa only [X,Y,Feedback.input,add_sub_add_left_eq_sub] using h p u v ⟨t,ht⟩
  refine le_trans (b := ∫ s in Ioc 0 t, 2*‖Y s-Z s‖^2 + 2*‖X s-Y s‖^2) ?_ ?_
  · refine integral_mono ((hm p u F).sub (hm q v G) |>.integrable_norm_pow (by norm_num))
      ((hy.const_mul _).add (hx.const_mul _)) ?_
    intro s
    change ‖X s-Z s‖^2 ≤ _
    refine (pow_le_pow_left₀ (norm_nonneg _) (show ‖X s - Z s‖ ≤ ‖X s - Y s‖ + ‖Y s - Z s‖ by simpa only [dist_eq_norm] using dist_triangle (X s) (Y s) (Z s)) 2).trans ?_
    nlinarith only [sq_nonneg (‖Y s-Z s‖ - ‖X s-Y s‖)]
  rw [integral_add (hy.const_mul _) (hx.const_mul _),integral_const_mul,
    integral_const_mul,mul_assoc 2 D]
  exact add_le_add (mul_le_mul_of_nonneg_left (feedback_cost d hT v F G ht) (by norm_num))
    (mul_le_mul_of_nonneg_left hb (by norm_num))

end SingleControl.Reversal
