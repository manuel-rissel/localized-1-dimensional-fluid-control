module
public import SingleControl.Theorems.Variation
public import SingleControl.InvisibleLocal

/-! # Reaching nearby observations using the fixed list of directions in Corollary 12.4 -/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.EndpointRank

variable {Ω Γ : Set Plane} {a T ν : ℝ} {F : ℝ → H Ω} {x : H Ω}
  {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ} {m : ℕ}

/-- The reference control may be arbitrarily small. Both the coordinate
coefficients and the resulting smooth perturbation tend to zero. -/
theorem local_adjustment (dom : Domain Ω Γ) (h : Inlet.Trace c φ)
    (hiii : Theorems.Steering p φ)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) (hx : Interior.Orthogonal Ω x)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin m)) (hL : Function.Surjective L) :
    Invisible.PulseVariation (wallEnd p φ ν a T x F) L := by
  have hv := corollary_12_4 dom h hiii hν ha hat hx hf L hL
  have hn := of_response dom (hiii.2.from_rest dom)
  have d : Interior.SmoothDomain Ω :=
    ⟨dom.isOpen,dom.bounded,dom.nonempty,dom.simplyConnected,dom.smooth⟩
  rw [restrict_Ioo_eq_restrict_Icc] at hf
  obtain ⟨P,hP,hv'⟩ := wall_analytic dom p h hn hν ha hat ((Interior.orthogonal_iff d x).mp hx) hf
  exact Invisible.pulse_variation hv hP hv'

end SingleControl.Theorems
