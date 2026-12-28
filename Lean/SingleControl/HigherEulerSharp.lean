module
public import SingleControl.HigherEulerReverse

/-! Exact energy growth bound for arbitrary pairs of times, via the
forward and reversed response graphs on the intervening subinterval. -/

@[expose] public noncomputable section
namespace SingleControl.HigherEuler
open Set Filter MeasureTheory Planar.Linearised Planar.Linearised.Wall
open LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open scoped Topology Interval ContDiff InnerProductSpace
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
variable (A : Operators dom V S) (hv : ContDiff ℝ ∞ (Function.uncurry V))
local notation "I" => Time S
open Planar.Interior Planar.Interior.Passage
variable {Y P : Motion Ω} {s t b : Time S} {x : Scalar Ω}
  {g : ℝ → Scalar Ω} {w : Time S → Scalar Ω}
  (hy : ∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (V t))

open Planar Planar.Interior.WallEvolution WallFlow SmoothFlow

variable {a T : ℝ} {M : ℝ → ℝ} {v z : X Ω}
theorem response_bound (h : Energy.Path dom Y S) (hT : T ≤ S) (ha : a ∈ Icc 0 T)
    (hM : Continuous M) (hn : ∀ t, 0 ≤ M t) (hg : Energy.Majorant dom Y S M)
    (hr : Response dom Y a T v z) :
    ‖energy Ω z‖ ≤ Real.exp (∫ t in a..T, M t) * ‖energy Ω v‖ := by
  have ht := shorten h hT
  rw [WallEvolution.unique ha hr (response ht.rich ha v)]
  exact Energy.bound_integral ht ha hM hn
    (fun t h₁ => hg t (Icc_subset_Icc_right hT h₁)) v

theorem inverse_bound (h : Energy.Path dom Y S) (hT : T ≤ S) (ha : a ∈ Icc 0 T)
    (hM : Continuous M) (hn : ∀ t, 0 ≤ M t) (hg : Energy.Majorant dom Y S M)
    (hr : Response dom Y a T v z) :
    ‖energy Ω v‖ ≤ Real.exp (∫ t in a..T, M t) * ‖energy Ω z‖ := by
  have hm : Energy.Majorant dom Y T M := fun t h₁ => hg t (Icc_subset_Icc_right hT h₁)
  have hp := response_bound (reverse_path (shorten h hT)) (sub_le_self T ha.1)
    (left_mem_Icc.mpr (sub_nonneg.mpr ha.2)) (hM.comp (continuous_const.sub continuous_id))
    (fun _ => hn _) (reverse_majorant hm) (reverse_response hr)
  simpa only [Function.comp_def,Pi.sub_apply,id_eq,intervalIntegral.integral_comp_sub_left,
    sub_sub_cancel,sub_zero] using hp

include hv hy in
theorem forward_response (h : Energy.Path dom Y S) (s t : I) (hst : s ≤ t) (v : X Ω) :
    Response dom Y s t v (velocity dom A.flow A.N t s v) := by
  have hr := response (shorten h t.property.2).rich
    (show (s:ℝ) ∈ Icc 0 (t:ℝ) from ⟨s.property.1,hst⟩) v
  rwa [response_identification A hv hy h s t hst hr] at hr

def growth (M : ℝ → ℝ) (s t : I) : ℝ :=
  Real.exp (∫ r in min (s:ℝ) t..max (s:ℝ) t, M r)

include hv hy in
theorem velocity_bound (h : Energy.Path dom Y S)
    (hM : Continuous M) (hn : ∀ t, 0 ≤ M t) (hg : Energy.Majorant dom Y S M)
    (t s : I) (v : X Ω) :
    ‖energy Ω (velocity dom A.flow A.N t s v)‖ ≤ growth M s t * ‖energy Ω v‖ := by
  rcases le_total s t with hst|hts
  · rw [growth,min_eq_left (show (s:ℝ) ≤ t from hst),max_eq_right (show (s:ℝ) ≤ t from hst)]
    exact response_bound h t.property.2 ⟨s.property.1,hst⟩ hM hn hg
      (forward_response A hv hy h s t hst v)
  rw [growth,min_eq_right (show (t:ℝ) ≤ s from hts),max_eq_left (show (t:ℝ) ≤ s from hts)]
  have hr := forward_response A hv hy h t s hts (velocity dom A.flow A.N t s v)
  rw [velocity_inverse] at hr
  exact inverse_bound h s.property.2 ⟨t.property.1,hts⟩ hM hn hg hr

end SingleControl.HigherEuler
