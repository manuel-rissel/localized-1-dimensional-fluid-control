module

public import SingleControl.PulseLedgerCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing work, jumps, and background terms
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

variable {Ω Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot} {T M K h γ β C : ℝ}
  {B : V Ω T →L[ℝ] Load Ω T} {R : ι → ℝ → H Ω} {u : V Ω T}
  {l : VelocityInterpolation Ω K} {F : Load Ω T} {U : ℝ → H Ω}
  {d : ι → H Ω} {S : ι → ℝ} {dom : Domain Ω Γ}

namespace Kinetic
private theorem integral_cost {E G : Type} [NormedAddCommGroup E] [NormedAddCommGroup G]
    {g v : ℝ → G} (f : Lp E 2 (time T)) (hg : MemLp g 2 (time T)) (hv : MemLp v 2 (time T))
    {t : ℝ} (ht : t ∈ Icc 0 T) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) {H : ℝ → ℝ}
    (hi : Integrable H (time T)) (he : ∀ᵐ r ∂time T, ‖v r‖^2 ≤ H r) :
    (∫ r in Ioc 0 t, a*‖f r‖^2 + b*‖v r‖^2 + 2*(‖g r‖*‖v r‖)) ≤
    a*‖f‖^2 + b*(∫ r in Ioc 0 t, H r) + 2*(∫ r in Ioc 0 t, ‖g r‖*‖v r‖) := by
  have hs : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hm := Measure.restrict_mono_set volume hs
  have hf : IntegrableOn (fun r => ‖f r‖^2) (Icc 0 T) :=
    (Lp.memLp f).integrable_norm_pow (by norm_num)
  have hh : IntegrableOn (fun r => ‖v r‖^2) (Ioc 0 t) :=
    (hv.mono_measure hm).integrable_norm_pow (by norm_num)
  have hj : IntegrableOn (fun r => ‖g r‖*‖v r‖) (Ioc 0 t) :=
    (hg.norm.integrable_mul hv.norm).mono_measure hm
  have hk := (hf.mono_set hs).const_mul a
  have hx := hh.const_mul b
  have hkh : IntegrableOn (fun x => a*‖f x‖^2+b*‖v x‖^2) (Ioc 0 t) := hk.add hx
  rw [integral_add hkh (hj.const_mul 2),integral_add hk hx,
    integral_const_mul,integral_const_mul,integral_const_mul,Lp.norm_sq_eq_integral_norm_sq]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (setIntegral_mono_set hf
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ => @hs _)) ha)
    (mul_le_mul_of_nonneg_left (integral_mono_ae hh (hi.mono_measure hm) (ae_mono hm he)) hb))
    le_rfl

def factor (dom : Domain Ω Γ) (M C X : ℝ) :=
  (X^2 + (2/δ dom 1)*X^2) + (2/δ dom 1*M^2) + (4*C^2+jumpFactor Ω C)

theorem factor_nn (dom : Domain Ω Γ) (M C X : ℝ) (hc : 0 ≤ C) : 0 ≤ factor dom M C X := by
  have := δ_pos dom zero_lt_one
  unfold factor jumpFactor
  positivity

private lemma combine_bound {x a b i c h m j s w X : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hi : 0 ≤ i)
    (hh : h ≤ 2*c^2*m) (hm : 0 ≤ m) (hj : 0 ≤ j) (hs : s ≤ j*m)
    (hw : w ≤ a*X^2 + b*i + 2*h) (hx : x ≤ X^2) :
    x+w+s ≤ (X^2+a*X^2+b+(4*c^2+j))*(1+i+m) := by
  refine (add_le_add (add_le_add hx hw) hs).trans ?_
  refine (add_le_add (add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)))) le_rfl).trans ?_
  apply le_of_sub_nonneg
  ring_nf
  positivity

variable (a : Kinetic γ h β C p S l B F u R U d)
include a

theorem budget (dom : Domain Ω Γ) (hb : Bounded B M) {t : ℝ} (ht : t ∈ Icc 0 T)
    {X : ℝ} (hx : ‖U 0‖ ≤ X) (hf : ‖F‖ ≤ X) :
    let E := energy dom M p F u R U d
    E t ≤ factor dom M C X*(1+(∫ r in Ioc 0 t, E r)+cost h p S E t) := by
  let E := energy dom M p F u R U d
  have hi : Integrable E (time T) := (a.en_mono dom M).integrableOn_isCompact isCompact_Icc
  have hv : MemLp (fun r => val Ω (u r)) 2 (time T) := (val Ω).comp_memLp' (Lp.memLp u)
  have hδ := δ_pos dom zero_lt_one
  have hC := a.nn
  have ha := integral_cost F (a.field.mem T) hv ht (2/δ dom 1) (2/δ dom 1*M^2)
    (by positivity) (by positivity) hi (a.velocity dom hb)
  have hj : 0 ≤ jumpFactor Ω C := by unfold jumpFactor; positivity
  exact combine_bound (by positivity) (by positivity)
    (integral_nonneg (en_nonneg dom M)) (a.work dom hb ht) (a.cost_nonneg E t) hj
    (a.jumps dom hb ht) (ha.trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf 2)
        (by positivity)) le_rfl) le_rfl)) (pow_le_pow_left₀ (norm_nonneg _) hx 2)

theorem inequality (dom : Domain Ω Γ) (hb : Bounded B M) {t : ℝ} (ht : t ∈ Icc 0 T)
    {X : ℝ} (hx : ‖U 0‖ ≤ X) (hf : ‖F‖ ≤ X) :
    History.EnergyInequality ι γ h β (factor dom M C X)
      (energy dom M p F u R U d) (fun r => ‖curl Ω (u r)‖^2) t := by
  let E := energy dom M p F u R U d
  have hs := a.schedule
  refine ⟨arrived (begins p) t,begins p,ends p,fun i => 1+S i,peak p E t,
    ⟨hs.gap,hs.step,fun i _ => hs.first i (Finset.mem_univ _),fun _ hi => mem_arrived.mp hi,
      fun i _ => hs.order i (Finset.mem_univ _),
      fun i _ j _ => hs.separate i (Finset.mem_univ _) j (Finset.mem_univ _)⟩,
    fun i _ => a.sample i,?_,a.budget dom hb ht hx hf⟩
  exact fun i _ => (sq_sqrt (en_nonneg dom M _)).le

end Kinetic
end SingleControl.Pulse.Cartesian
