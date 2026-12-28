module
public import SingleControl.HigherEulerIdentify

/-! Reverse a smooth background path together with its response and energy majorant. -/

@[expose] public noncomputable section
namespace SingleControl.HigherEuler
open Set Filter MeasureTheory Planar.Linearised Planar.Linearised.Wall
open LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open scoped Topology Interval ContDiff InnerProductSpace
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
variable (A : Operators dom V S) (hv : ContDiff ℝ ∞ (Function.uncurry V))
open Planar.Interior Planar.Interior.Passage
variable {Y P : Motion Ω} {s t b : Time S} {x : Scalar Ω}
  {g : ℝ → Scalar Ω} {w : Time S → Scalar Ω}
  (hy : ∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (V t))

open Planar Planar.Interior.WallEvolution WallFlow SmoothFlow
local notation "μ" => volume.restrict Ω

variable {a T : ℝ} {M : ℝ → ℝ} {v z : X Ω}
theorem shorten (h : Energy.Path dom Y S) (hT : T ≤ S) : Energy.Path dom Y T := by
  obtain ⟨V,hv,hy⟩ := h.smooth
  obtain ⟨f,hf,K,hK,hi,hw⟩ := h.vorticity
  have hi' : Icc (0:ℝ) T ⊆ Icc 0 S := Icc_subset_Icc_right hT
  exact ⟨fun r hr => h.admissible r (hi' hr),⟨V,hv,fun r hr => hy r (hi' hr)⟩,
    f,hf,K,hK,hi,fun r hr => hw r (hi' hr)⟩

theorem reverse_velocity (hu : Velocity dom (Y.q a) (V a)) :
    Velocity dom (-(Y.q a)) (-(V a)) := by
  change (fun x => vectorEquiv.symm (curlVelocity dom (-(Y.q a).1) x)) =ᵐ[μ] _
  rw [map_neg]
  filter_upwards [hu,Lp.coeFn_neg (curlVelocity dom (Y.q a).1)] with x hx hn
  rw [hn,Pi.neg_apply,map_neg,Pi.neg_apply]
  exact congrArg Neg.neg hx

theorem reverse_path (h : Energy.Path dom Y T) : Energy.Path dom (Y.backward T) T := by
  obtain ⟨V,hv,hy⟩ := h.smooth
  obtain ⟨f,hf,K,hK,hi,hw⟩ := h.vorticity
  have ht := (contDiff_const (c := T) (𝕜 := ℝ) (n := ∞) (E := ℝ × Plane)).sub contDiff_fst
  refine ⟨fun r hr => (valid dom).neg_mem (h.admissible _ (reflect_time hr)),?_,?_⟩
  · exact ⟨fun r => -V (T-r),(hv.comp (ht.prodMk contDiff_snd)).neg,
      fun r hr => reverse_velocity (hy _ (reflect_time hr))⟩
  refine ⟨fun r => -f (T-r),(hf.comp (ht.prodMk contDiff_snd)).neg,K,hK,hi,fun r hr => ?_⟩
  obtain ⟨ht',he⟩ := hw _ (reflect_time hr)
  exact ⟨by rw [tsupport_neg]; exact ht',(Lp.coeFn_neg _).trans he.neg⟩

theorem reverse_response (h : Response dom Y a T v z) :
    Response dom (Y.backward T) 0 (T-a) z v := by
  intro ε hε
  obtain ⟨P,hp,h₀,h₁⟩ := h ε hε
  refine ⟨turnTime P T,?_,?_,?_⟩
  · intro r hr
    obtain ⟨hu,hd⟩ := hp (T-r) ⟨le_sub_comm.mp hr.2,sub_le_self T hr.1⟩
    refine ⟨hu,?_⟩
    change ‖defect 0 (-Y.q (T-r)) (P.q (T-r)) (-P.r (T-r))‖ < ε
    rw [defect_neg,norm_neg]
    exact hd
  · simpa only [turnTime,sub_zero] using h₁
  · simpa only [turnTime,sub_sub_cancel] using h₀

theorem reverse_majorant (h : Energy.Majorant dom Y T M) :
    Energy.Majorant dom (Y.backward T) T (fun r => M (T-r)) := by
  intro r hr Z hZ
  have he : linearized ((Y.backward T).q r) Z = -linearized (Y.q (T-r)) Z := by
    change (-(Y.q (T-r)).2.2.1) Z.1 + Z.2.2.1 (-(Y.q (T-r)).1) = -(_ + _)
    rw [neg_apply,map_neg,neg_add]
  rw [he,map_neg,inner_neg_right,abs_neg]
  exact h _ (reflect_time hr) Z hZ

end SingleControl.HigherEuler
