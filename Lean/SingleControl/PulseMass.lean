module

public import SingleControl.PulseEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Physical mass and fourth power of a packet

The change of variables on the inner collar reduces the mass estimate
to an exponential integral on a half-line. The interior core needs
only its finite area and the bound obtained by comparison.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

variable {L δ ρ K M : ℝ} {A E : Set Plane} {p : Plane → ℝ} {f : Frame L}

namespace Envelope
variable (h : Envelope f A E δ ρ K p)
include h

private lemma mass_line (s : ℝ) (hM : 0 ≤ M)
    (hm : ∀ d ∈ Ioo 0 δ, |f.J s d| ≤ M) :
    ‖∫ d in Ioo 0 δ, f.J s d * |p (f.chart s d)|‖ ≤ M*K := by
  have hK := h.nn
  have hρ := h.pos
  have hn : -1 / ρ < 0 := div_neg_of_neg_of_pos (by norm_num) hρ
  have hi : IntegrableOn (fun x => M*K/ρ * exp (-1/ρ*x)) (Ioi 0) := (integrableOn_exp_mul_Ioi hn 0).const_mul (M*K/ρ)
  have hsub : Ioo (0:ℝ) δ ⊆ Ioi 0 := fun _ h => h.1
  refine (norm_integral_le_of_norm_le (hi.mono_set hsub) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with d hd
    rw [Real.norm_eq_abs,abs_mul,abs_abs]
    refine (mul_le_mul (hm d hd) (h.collar s d (Ioo_subset_Icc_self hd))
      (abs_nonneg _) hM).trans_eq ?_
    rw [show -1/ρ*d = -(d/ρ) by ring]
    ring
  · have he := setIntegral_mono_set hi (Eventually.of_forall fun d => by
      change 0 ≤ M*K/ρ * exp (-1/ρ*d)
      positivity) ((Eventually.of_forall fun _ => @hsub _) :
        Ioo (0:ℝ) δ ≤ᵐ[volume] Ioi 0)
    refine he.trans_eq ?_
    rw [integral_const_mul,integral_exp_mul_Ioi hn,mul_zero,exp_zero]
    field_simp

lemma mass (T : Tube f A E δ) (hρ : ρ ≤ 1) (hM : 0 ≤ M)
    (hm : ∀ s ∈ Ico 0 L, ∀ d ∈ Ioo 0 δ, |f.J s d| ≤ M) :
    (∫ x in interior A, |p x|) ≤ M*K*L + (4*K/δ^2)*volume.real E := by
  have hs : f.map '' strip L δ ⊆ A := by
    refine Subset.trans ?_ (interior_subset (s := A))
    rw [T.part]
    exact subset_union_left
  have hi : IntegrableOn (fun x => |p x|) A := h.cont.abs.integrableOn_compact T.compact
  rw [T.part,setIntegral_union T.disjoint T.core.measurableSet
    (hi.mono_set hs) (hi.mono_set T.core_subset),T.volume_formula _ hi]
  apply add_le_add
  · refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    have he := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (f := fun s => ∫ d in Ioo 0 δ, f.J s d * |p (f.chart s d)|)
      (by simp : volume (Ico (0:ℝ) L) < ⊤) (fun s h' => h.mass_line s hM (hm s h'))
    simpa only [volume_real_Ico,sub_zero,max_eq_left f.length.le] using he
  · refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const T.core.measure_lt_top ?_
    intro x hx
    rw [Real.norm_eq_abs,abs_abs]
    have hk := h.nn
    exact (h.core_quadratic T.depth hx).trans (mul_le_of_le_one_right (by positivity) hρ)

lemma fourth (T : Tube f A E δ) (hM : (∫ x in interior A, |p x|) ≤ M) :
    (∫ x in interior A, |p x|^4) ≤ (K/ρ)^3*M := by
  have hK := h.nn
  have hρ := h.pos
  have hi : IntegrableOn (fun x => |p x|) A := h.cont.abs.integrableOn_compact T.compact
  have hj : IntegrableOn (fun x => |p x|^4) A := (h.cont.abs.pow 4).integrableOn_compact T.compact
  refine (setIntegral_mono_on (hj.mono_set interior_subset)
    ((hi.mono_set interior_subset).const_mul ((K/ρ)^3)) isOpen_interior.measurableSet ?_).trans ?_
  · intro x hx
    rw [show (4:ℕ) = 3+1 from rfl,pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h.uniform T hx) 3)
      (abs_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hM (by positivity)

end Envelope

namespace Tube
variable (T : Tube f A E δ)
include T

theorem mass_bound (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ ∈ Ioo 0 δ, ∀ p : Plane → ℝ, Envelope f A E δ ρ K p →
      (∫ x in interior A, |p x|) ≤ C ∧
      (∫ x in interior A, |p x|^4) ≤ (K/ρ)^3*C := by
  have hc : Continuous (Function.uncurry f.J) := by unfold Function.uncurry Frame.J; fun_prop
  obtain ⟨M,hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc 0 L ×ˢ Icc 0 δ) hc.continuousOn
  have hM := (norm_nonneg _).trans (hm (0,0) ⟨⟨le_rfl,f.length.le⟩,le_rfl,T.depth.le⟩)
  have hL := f.length
  refine ⟨M*K*L+(4*K/δ^2)*volume.real E,by positivity,fun ρ hρ p h => ?_⟩
  have hh := h.mass T (hρ.2.le.trans T.small) hM (by
    intro s hs d hd
    simpa [Function.uncurry] using hm (s,d) ⟨Ico_subset_Icc_self hs,Ioo_subset_Icc_self hd⟩)
  exact ⟨hh,h.fourth T hh⟩

end Tube
end SingleControl.Pulse.Cartesian
