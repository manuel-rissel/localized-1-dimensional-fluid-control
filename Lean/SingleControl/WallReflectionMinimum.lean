module
public import SingleControl.WallReflection

/-! # The distance to the constant-curl field is minimized by the zero control -/

@[expose] public noncomputable section
namespace SingleControl.Reflection
open LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Set Filter
open Planar.ArcControl
open scoped InnerProductSpace ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {φ : ℝ → ℝ}


theorem zero_momentum (Ω : Set Plane) (ν T : ℝ) :
    Momentum (Ω := Ω) ν T 0 0 0 := by
  intro f hf hk hs hd χ hχ hc ht
  have he (t : ℝ) : Spatial.residual ν (0 : H Ω) 0 0 f χ t =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [Lp.coeFn_zero Vec 2 (volume.restrict Ω)] with x hx
    have hz (i : Fin 2) : (0 : H1 Ω).val i.succ x = 0 := hx
    simp only [Spatial.residual,hz,hx,Pi.zero_apply,PiLp.zero_apply,inner_zero_left,
      mul_zero,sub_zero,Finset.sum_const_zero,add_zero]
  have hi : (fun t => ∫ x in Ω, Spatial.residual ν (0 : H Ω) 0 0 f χ t x) = 0 := by
    funext t
    exact (integral_congr_ae (he t)).trans (integral_zero _ _)
  refine ⟨Eventually.of_forall (fun t => (integrable_zero _ _ _).congr (he t).symm),?_,?_⟩
  · exact hi.symm ▸ (show IntegrableOn (0 : ℝ → ℝ) (Ioo 0 T) from integrable_zero _ _ _)
  · exact (congrArg (fun g : ℝ → ℝ => ∫ s in Ioo 0 T, g s) hi).trans (integral_zero _ _)

/-- All four components vanish throughout the interval. -/
def stationary (p : Densities c) (φ : ℝ → ℝ) (ν T : ℝ) : Wall.Motion p φ ν T 0 0 where
  U := 0
  u := 0
  vort := 0
  Dvort := 0
  continuous := continuousOn_const
  energy := MemLp.zero
  value _ _ := rfl
  curl _ _ := (isCurl_iff _ _).mpr (map_zero _)
  curl_continuous := continuousOn_const
  curl_energy _ _ _ := MemLp.zero
  momentum := zero_momentum Ω ν T
  normal := by
    intro t ht q hq hk
    simp only [Pi.zero_apply, zero_mul,mul_zero,integral_zero]
    refine Eq.trans (integral_congr_ae ?_) (integral_zero _ _)
    filter_upwards [Lp.coeFn_zero Vec 2 (volume.restrict Ω)] with x hx
    rw [hx,Pi.zero_apply,inner_zero_right]
  vorticity := by
    apply Eventually.of_forall
    intro t i q hq hk
    simp only [Pi.zero_apply, zero_mul,mul_zero,integral_zero]
    refine Eq.trans (integral_congr_ae ?_) (integral_zero _ _)
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
    rw [hx,Pi.zero_apply,zero_mul,zero_mul,zero_add]

def terminalDistances (dom : Domain Ω Γ) (p : Densities c) (φ : ℝ → ℝ) (ν T : ℝ)
    (A : Set (ℝ → ℝ)) : Set ℝ :=
  {d | ∃ α ∈ A, ∃ m : Wall.Motion p φ ν T 0 α, m.U 0 = 0 ∧
    d = ‖m.U T - val Ω (Wall.KOne dom)‖}

namespace Symmetric
variable {S : Mirror} {ν T : ℝ} (h : Symmetric S p φ) (dom : Domain Ω Γ) (hφ : Continuous φ)
include h hφ

/-- Any control family containing zero has this same exact minimum. -/
theorem minimum (hν : 0 < ν) (hT : 0 < T) {A : Set (ℝ → ℝ)} (hA : 0 ∈ A) :
    IsLeast (terminalDistances dom p φ ν T A) ‖val Ω (Wall.KOne dom)‖ := by
  refine ⟨⟨0,hA,stationary p φ ν T,rfl,?_⟩,?_⟩
  · change _ = ‖0 - val Ω (Wall.KOne dom)‖
    rw [zero_sub,norm_neg]
  · rintro d ⟨α,_,m,h₀,rfl⟩
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [h.distance_sq dom hφ hν hT m h₀]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem infimum (hν : 0 < ν) (hT : 0 < T) {A : Set (ℝ → ℝ)} (hA : 0 ∈ A) :
    sInf (terminalDistances dom p φ ν T A) = ‖val Ω (Wall.KOne dom)‖ :=
  (h.minimum dom hφ hν hT hA).csInf_eq

theorem admissible_minimum (hν : 0 < ν) (hT : 0 < T) (b : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    IsLeast (terminalDistances dom p φ ν T {α | Wall.Admissible T b ζ α})
      ‖val Ω (Wall.KOne dom)‖ := by
  apply h.minimum dom hφ hν hT
  exact ⟨contDiff_const,HasCompactSupport.zero,by simp,by simp,fun _ _ => by simpa using hζ⟩


end Symmetric
end SingleControl.Reflection
