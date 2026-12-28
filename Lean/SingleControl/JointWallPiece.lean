module
public import SingleControl.JointWallWord

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Primitive estimates for successive unbalanced wall controls -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


variable {w w' e e' : ℝ}

/-- The compensation and final cut carry opposite nonzero normal integrals. -/
structure Piece (a b w e : ℝ) (α : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ α
  compact : HasCompactSupport α
  support : tsupport α ⊆ Ioo a b
  total : Pulse.primitive α b = w
  bound : ∀ t ∈ Icc 0 b, |Pulse.primitive α t| ≤ e

theorem Piece.of_admissible (h : Admissible b a η α) : Piece a b 0 η α :=
  ⟨h.smooth,h.compact,h.support,h.zero,fun t ht => (h.small t ht).le⟩

theorem Piece.balanced (h : Piece a b w e α) (hz : w = 0) (he : e < η) :
    Admissible b a η α :=
  ⟨h.smooth,h.compact,h.support,h.total.trans hz,fun t ht => (h.bound t ht).trans_lt he⟩

theorem Piece.left (h : Piece a b w e α) (ht : t ≤ a) : α t = 0 :=
  Function.notMem_support.mp fun hn => (h.support (subset_tsupport _ hn)).1.not_ge ht

theorem Piece.right (h : Piece a b w e α) (ht : b ≤ t) : α t = 0 :=
  Function.notMem_support.mp fun hn => (h.support (subset_tsupport _ hn)).2.not_ge ht

theorem Piece.prior (h : Piece a b w e α) (ha : 0 ≤ a) (ht : t ≤ a) :
    Pulse.primitive α t = 0 := by
  refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
    intervalIntegral.integral_zero
  exact fun _ hs => h.left (hs.2.trans (max_le ha ht))

theorem Piece.post (h : Piece a b w e α) (ht : b ≤ t) :
    Pulse.primitive α t = w := by
  have he : (∫ s in b..t, α s) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le ht]
    exact fun _ hs => h.right hs.1
  have hc := h.smooth.continuous
  rw [← h.total,Pulse.primitive,Pulse.primitive,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 b)
      (hc.intervalIntegrable b t),he,add_zero]

theorem Piece.add (h : Piece a b w e α) (h' : Piece b T w' e' β)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ T) :
    Piece a T (w+w') (e+e') (α+β) := by
  have hp (t : ℝ) : Pulse.primitive (α+β) t = Pulse.primitive α t + Pulse.primitive β t := by
    simp only [Pulse.primitive,Pi.add_apply]
    rw [intervalIntegral.integral_add (h.smooth.continuous.intervalIntegrable _ _)
      (h'.smooth.continuous.intervalIntegrable _ _)]
  refine ⟨h.smooth.add h'.smooth,h.compact.add h'.compact,
    (tsupport_add _ _).trans (union_subset (h.support.trans (Ioo_subset_Ioo_right hbt))
      (h'.support.trans (Ioo_subset_Ioo_left hab))),?_,?_⟩
  · rw [hp,h.post hbt,h'.total]
  intro t ht
  rw [hp]
  refine (abs_add_le _ _).trans (add_le_add ?_ (h'.bound _ ht))
  rcases le_total t b with htb|htb
  · exact h.bound _ ⟨ht.1,htb⟩
  rw [h.post htb,← h.total]
  exact h.bound _ ⟨ha.trans hab,le_rfl⟩

theorem Piece.shift (h : Piece 0 d w e α) (ha : 0 ≤ a) (hd : 0 < d) :
    Piece a (a+d) w e (delay a α) := by
  have hp (t : ℝ) : Pulse.primitive (delay a α) t = Pulse.primitive α (t-a) := by
    have hc := h.smooth.continuous
    have hz := h.prior le_rfl (sub_le_self 0 ha)
    unfold Pulse.primitive at *
    unfold delay
    rw [intervalIntegral.integral_comp_sub_right,
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0)
        (hc.intervalIntegrable 0 _),intervalIntegral.integral_symm 0 (0-a),hz,neg_zero,zero_add]
  have hc := IsCompact.image (s := tsupport α) h.compact
    (continuous_const.add continuous_id : Continuous (fun t => a+t))
  have hi : (fun t => a+t) '' Ioo 0 d ⊆ Ioo a (a+d) := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨lt_add_of_pos_right _ ht.1,add_lt_add_right ht.2 _⟩
  refine ⟨h.smooth.comp (contDiff_id.sub contDiff_const),
    hc.of_isClosed_subset (isClosed_tsupport _) (delayed_support (Subset.refl _) a),
    (delayed_support h.support a).trans hi,?_,?_⟩
  · rw [hp,add_sub_cancel_left,h.total]
  intro t ht
  rw [hp]
  rcases le_total t a with hta|hta
  · rw [h.prior le_rfl (sub_nonpos.mpr hta),← h.prior le_rfl le_rfl]
    exact h.bound _ ⟨le_rfl,hd.le⟩
  exact h.bound _ ⟨sub_nonneg.mpr hta,sub_le_iff_le_add'.mpr ht.2⟩

theorem Acts.join (hα : Piece a b w e α) (hβ : Piece b T w' e' β)
    (hab : a ≤ b) (hbt : b ≤ T)
    (h : Acts dom c Y φ a b F α x q)
    (h' : Acts dom c Y φ b T F β (recover dom q) z) :
    Acts dom c Y φ a T F (α+β) x z := by
  intro U hU hx
  have h₁ : EqOn (α+β) α (Icc a b) := fun _ ht => by
    rw [Pi.add_apply,hβ.left ht.2,add_zero]
  have h₂ : EqOn (α+β) β (Icc b T) := fun _ ht => by
    rw [Pi.add_apply,hα.right ht.1,zero_add]
  exact h' U (hU.part hab le_rfl h₂) (h U (hU.part le_rfl hbt h₁) hx)

end SingleControl.JointWall
