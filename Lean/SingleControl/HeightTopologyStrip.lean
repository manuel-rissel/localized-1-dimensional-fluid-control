module
public import SingleControl.HeightTopologyPaths
public import Mathlib.Analysis.Calculus.Deriv.Abs

/-! # Signed traces of equal weight at every preimage -/

@[expose] public noncomputable section
namespace SingleControl.HeightTopology
open Set Filter TopologicalSpace Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet
open scoped ContDiff Topology Distributions

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c}

variable {a b : ℝ}

/-- Smooth functions compactly supported in the open height interval. -/
def tests (a b : ℝ) : Submodule ℝ (Window a b) where
  carrier := {q | tsupport (⇑q) ⊆ Ioo a b}
  zero_mem' := by change tsupport (0 : ℝ → ℝ) ⊆ Ioo a b; simp
  add_mem' := fun {f g} hf hg => (tsupport_add f g).trans (union_subset hf hg)
  smul_mem' := fun t f hf => (tsupport_smul_subset_right (fun _ => t) f).trans hf

/-- Only regularity and strict height bounds on the open interval
are needed. These hold in particular under the closed-interval hypothesis. -/
structure Strip (p : Densities c) (a b : ℝ) : Prop where
  nonempty : a < b
  positive : ∀ t ∈ Ioo a b, 0 < t
  reg : ∀ t ∈ Ioo a b, Regular p t
  below : ∀ t ∈ Ioo a b, ∃ x, t < p.u x

namespace Strip

theorem pair (h : Strip p a b) {t : ℝ} (ht : t ∈ Ioo a b) :
    ∃ x y : ℝ, x < y ∧ p.u x = t ∧ p.u y = t := by
  obtain ⟨w,hw⟩ := h.below t ht
  have hi := positive_preimage p ((h.positive t ht).trans hw) (y := w) rfl
  have hl : p.u 0 < t := by rw [p.in_off _ (by simp)]; exact h.positive t ht
  have hr : p.u c.L < t := by rw [p.in_off _ (by simp)]; exact h.positive t ht
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo hi.1.le p.smooth_u.continuous.continuousOn ⟨hl,hw⟩
  obtain ⟨y,hy,he'⟩ := intermediate_value_Ioo' hi.2.le p.smooth_u.continuous.continuousOn ⟨hr,hw⟩
  exact ⟨x,y,hx.2.trans hy.1,he,he'⟩

theorem zero_outside (q : tests a b) {t : ℝ} (ht : t ∉ Ioo a b) : q.val t = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => ht (q.property h)

def formula (p : Densities c) (q : tests a b) (x : ℝ) :=
  q.val (p.u x) / (deriv p.u x * |deriv p.u x|)

theorem trace (h : Strip p a b) (q : tests a b) : Trace c (formula p q) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : p.u x ∈ Ioo a b
    · have hn := h.reg _ hx x rfl
      have hd := (contDiff_infty_iff_deriv.mp p.smooth_u).2.contDiffAt (x := x)
      exact (q.val.contDiff.comp p.smooth_u).contDiffAt.div (hd.mul (hd.abs hn))
        (mul_ne_zero hn (abs_ne_zero.mpr hn))
    have hz : (⇑q.val) =ᶠ[𝓝 (p.u x)] (fun _ => 0) :=
      notMem_tsupport_iff_eventuallyEq.mp fun h => hx (q.property h)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [p.smooth_u.continuous.continuousAt.eventually hz] with y hy
    simp only [formula,hy,zero_div]
  intro x hx
  have hi : p.u x ∉ Ioo a b := fun h' => hx (positive_preimage p (h.positive _ h') rfl)
  rw [formula,zero_outside q hi,zero_div]

/-- Linear parametrization by arbitrary compactly supported smooth
functions of the height, with division by the signed squared slope. -/
def lift (h : Strip p a b) : tests a b →ₗ[ℝ] Signal c where
  toFun q := of_trace (h.trace q)
  map_add' q r := by
    apply DFunLike.ext
    intro x
    change (q.val (p.u x) + r.val (p.u x)) / _ = _ / _ + _ / _
    exact add_div _ _ _
  map_smul' t q := by
    apply DFunLike.ext
    intro x
    change (t * q.val (p.u x)) / _ = t * (_ / _)
    exact mul_div_assoc _ _ _

theorem lift_eq (h : Strip p a b) (q : tests a b) (x : ℝ) :
    h.lift q x = q.val (p.u x) / (deriv p.u x * |deriv p.u x|) := rfl

theorem weight_eq (h : Strip p a b) (q : tests a b) (x : ℝ) :
    weight p (h.lift q) x = q.val (p.u x) := by
  rw [weight,h.lift_eq,mul_assoc]
  by_cases hx : p.u x ∈ Ioo a b
  · have hn := h.reg _ hx x rfl
    exact div_mul_cancel₀ _ (mul_ne_zero hn (abs_ne_zero.mpr hn))
  rw [zero_outside q hx,zero_div,zero_mul]

theorem injective (h : Strip p a b) : Function.Injective h.lift := by
  intro q r he
  apply Subtype.ext
  apply DFunLike.ext
  intro t
  by_cases ht : t ∈ Ioo a b
  · obtain ⟨x,_,_,rfl,_⟩ := h.pair ht
    rw [← h.weight_eq,← h.weight_eq,he]
  rw [zero_outside q ht,zero_outside r ht]

theorem fails (h : Strip p a b) (q : tests a b) : ¬ HeightTest p (h.lift q) := by
  rintro ⟨t,_,_,i,hn,hi⟩
  rw [h.weight_eq,i.property] at hn
  have ht : t ∈ Ioo a b := q.property (subset_tsupport _ hn)
  obtain ⟨x,y,hxy,hx,hy⟩ := h.pair ht
  have hf (w) (hw : p.u w = t) : i.val = w := by
    by_contra hne
    apply hi ⟨w,hw⟩ (fun he => hne (congrArg Subtype.val he))
    change weight p (h.lift q) i.val = weight p (h.lift q) w
    rw [h.weight_eq,h.weight_eq,i.property,hw]
  exact hxy.ne ((hf x hx).symm.trans (hf y hy))

theorem overlap (h : Strip p a b) (q : tests a b) (hn : h.lift q ≠ 0) :
    Overlap p (h.lift q) := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp (trace_ne hn)
  have hx' : h.lift q x ≠ 0 := hx
  have hi : p.u x ∈ Ioo a b := by
    by_contra hh
    exact hx' (by rw [h.lift_eq,zero_outside q hh,zero_div])
  exact ⟨x,positive_preimage p (h.positive _ hi) rfl,mul_ne_zero hx' (h.reg _ hi x rfl)⟩

end Strip
end SingleControl.HeightTopology
