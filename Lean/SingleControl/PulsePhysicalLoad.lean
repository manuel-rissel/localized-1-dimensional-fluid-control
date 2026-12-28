module

public import SingleControl.PulsePhysicalLocal
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identifying the background velocity load
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

variable {A Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T Δ K C M : ℝ} {dom : Domain (interior A) Γ}
  {W : ℝ → (Scalar (interior A))} {Q : ι → ℝ → (Scalar (interior A))} {V : (H (interior A))} {Y : ℝ → (H (interior A))}
  {F D P : ℝ → (H (interior A))} {L : ι → ℝ → (H (interior A))}
  {g : ℝ → X (interior A) → ℝ} {G : Load (interior A) T}

open SlotEnergy
variable {γ h B : ℝ} {u : SingleControl.Cone.Rough.V (interior A) T}
  {l : VelocityInterpolation (interior A) K} {f : ι → Flow}

def BodyWall (F : ℝ → (H (interior A))) (g : ℝ → X (interior A) → ℝ) (J : Load (interior A) T) :=
  ∀ᵐ t ∂time T, ∀ w : X (interior A), J t w = ⟪val (interior A) w,F t⟫_ℝ + g t w

def DriftLoad (Y : ℝ → (H (interior A))) (R : SingleControl.Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T) :=
  ∀ u, ∀ᵐ t ∂time T, ∀ w : X (interior A), R u t w =
    -⟪Flux.term (curl (interior A) (u t)) (Y t),testGradient w⟫_ℝ

private theorem load_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G J R : Lp (E →L[ℝ] ℝ) 2 (time T)}
    (h : ∀ᵐ t ∂time T, ∀ w : E, G t w = J t w + R t w) : G = J+R := by
  apply Lp.ext
  filter_upwards [h,Lp.coeFn_add J R] with t ht h'
  rw [h']
  exact ContinuousLinearMap.ext ht

namespace PhysicalData
variable {R : SingleControl.Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {J : Load (interior A) T} (a : PhysicalData dom T γ h B C M p W G)
include a

theorem load_eq (hb : BodyWall a.F a.g J) (hr : DriftLoad a.Y R)
    (hu : ∀ᵐ t ∂time T, val (interior A) (u t) = recover dom (remainder p a.Q W t)) :
    G = J + R u := by
  apply load_add
  filter_upwards [a.load,hb,hr u,hu] with t hg h₁ h₂ hv
  have hc : curl (interior A) (u t) = remainder p a.Q W t := by
    have he : u t = reconstruction dom.curl_bijective (remainder p a.Q W t) :=
      val_injective dom.isOpen hv
    rw [he,curl_reconstruction]
  intro w
  have he := (h₂ w).trans
    (congrArg (fun x => -⟪Flux.term x (a.Y t),testGradient w⟫_ℝ) hc)
  exact (hg w).trans ((sub_eq_add_neg _ _).trans (congrArg₂ (·+·) (h₁ w) he).symm)

theorem corrected (l : VelocityInterpolation (interior A) K) (hb : BodyWall a.F a.g J)
    (hd : DriftLoad a.Y R)
    (hc : 0 ≤ C) (hm : 0 ≤ M) (hg : 0 ≤ γ*h) (hp : Packed T Δ p)
    (hr : ∀ i, (p i).r ≤ 1) :
    ∃ (u : SingleControl.Cone.Rough.V (interior A) T)
      (q : LocalPath dom T γ h B C M p (remainder p a.Q W) l (J+R u) u),
      q.W = a.lift ∧ q.flow = a.flow := by
  have hs := a.local_path l hc hm hg hp hr
  let u := hs.choose
  let q := hs.choose_spec.choose
  have hq := hs.choose_spec.choose_spec
  refine ⟨u,?_⟩
  rw [← a.load_eq hb hd q.represents]
  exact ⟨q,hq⟩

end PhysicalData
end SingleControl.Pulse.Cartesian
