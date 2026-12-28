module

public import Planar.Comparison.Lateral
public import Boundary.TimedArc

/-! # Terminal destinations and comparison windows -/

@[expose] public noncomputable section
namespace Planar.Comparison
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 310000

variable {dom : Domain Ω Γ} {A B C L M R S T δ κ ν r q η a b : ℝ}
  {z : Scalar Ω} {e : ℝ → ℝ} {V : ℝ → Plane → Vec} {D : Drift Ω}
  {u : ℝ → Scalar Ω} {W : ℝ → H Ω} {f : ℝ → Plane → ℝ}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) S)
open Metric

variable {x : Plane}
def arrival (g : TimedFlow V) (a b : ℝ) (x : Plane) (t : ℝ) (y : Plane) : ℝ :=
  ‖vector (g.move (a+t) b y) - vector x‖

theorem continuous_arrival (g : TimedFlow V) (a b : ℝ) (x : Plane) (t : ℝ) :
    Continuous (arrival g a b x t) :=
  by
    have h : Continuous (fun y => g.move (a+t) b y) :=
      g.smooth.continuous.comp ((continuous_const (y := (a+t,b))).prodMk
        (continuous_id (X := Plane)))
    exact ((vectorEquiv.continuous.comp h).sub (continuous_const (y := vector x))).norm

/-- Use the forward map from the data to the terminal slice to
construct a window for the backward characteristic through x. -/
theorem arrival_constants (dom : Domain Ω Γ) (g : TimedFlow V)
    (hv : ContDiff ℝ ∞ (fun p : ℝ × Plane => V p.1 p.2)) (hS : 0 < S) :
    ∃ L H : ℝ, 0 ≤ L ∧ 0 < H ∧
      ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ S → ∀ x ∈ Ω,
      ∀ {r η : ℝ} {z : Scalar Ω} {f : ℝ → Plane → ℝ},
      (∀ᵐ y ∂μΩ, arrival g a b x 0 y < r → |z y| ≤ η) →
      (∀ t ∈ Icc 0 (b-a), ∀ y ∈ frontier Ω, arrival g a b x t y < r → |f t y| ≤ η) →
      Sees Ω (fun s => V (a+s)) (b-a) z f x 0 η L (r/H) := by
  obtain ⟨L,hL,hz⟩ := g.arcs dom hv hS
  obtain ⟨J,hJ,hmove⟩ := g.stability_closure dom hS
  let P := vectorEquiv.toContinuousLinearMap
  let H := (‖P‖+1)*J
  have hH : 0 < H := by unfold H; positivity
  refine ⟨L,H,hL,hH,?_⟩
  intro a b ha hab hb x hx r η z f hi hf
  let w (t : ℝ) := vector (g.move b (a+t) x)
  have ht : b ∈ Icc 0 S := ⟨ha.trans hab,hb⟩
  have hmv {t : ℝ} (h : t ∈ Icc 0 (b-a)) {y : Plane} (hy : y ∈ closure Ω)
      (hw : ‖vector y - w t‖ < r/H) : arrival g a b x t y < r := by
    have hs : a+t ∈ Icc 0 S := ⟨add_nonneg ha h.1,by linarith [h.2]⟩
    have h₁ := hmove b ht x hx (a+t) hs b ht y hy
    rw [g.identity,dist_comm,dist_eq_norm] at h₁
    change ‖P (g.move (a+t) b y) - P x‖ < r
    rw [← map_sub]
    refine (P.le_opNorm _).trans_lt ?_
    have h₂ := mul_le_mul (le_add_of_nonneg_right zero_le_one) h₁ (norm_nonneg _)
      (show 0 ≤ ‖P‖+1 by positivity)
    rw [← mul_assoc] at h₂
    exact h₂.trans_lt (by rw [mul_comm H]; exact (lt_div_iff₀ hH).mp hw)
  have hArc : ReferenceArc Ω (fun s => V (a+s)) (b-a) x 0 L w := by
    obtain ⟨_,_,_,hz',⟨v,hv',hd⟩,hend⟩ := hz b ht x hx a ⟨ha,hab⟩
    unfold ReferenceArc
    rw [sub_zero]
    refine ⟨le_rfl,sub_nonneg.mpr hab,hL,hz',⟨v,hv',?_⟩,hend⟩
    simpa only [zero_add] using hd
  refine ⟨0,w,hArc,Or.inl ⟨rfl,?_⟩,?_⟩
  · filter_upwards [hi,ae_restrict_mem dom.isOpen.measurableSet] with y hy hy'
    intro hw
    rw [sub_zero]
    exact hy (hmv (left_mem_Icc.mpr (sub_nonneg.mpr hab)) (subset_closure hy') hw)
  rw [sub_zero]
  intro t h y hy hw
  rw [zero_add,sub_zero]
  exact hf t h y hy (hmv h (frontier_subset_closure hy) hw)

end Planar.Comparison
