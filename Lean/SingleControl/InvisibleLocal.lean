module
public import SingleControl.EndpointRankFinal
public import SingleControl.InvisibleLocalPulses

/-! # Local inversion on the same finite pulse space at every regular control -/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}

open EndpointRank Planar.ArcControl
variable {m : ℕ} {wall : Bool} {a : ℝ}
  {R : space a T wall → X Ω → Prop}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The same pulse list works on an open dense set. At every such
reference point a small perturbation along that list reaches every
nearby observation. Reference points exist in each neighborhood of zero. -/
def PulseVariation (R : space a T wall → X Ω → Prop)
    (L : X Ω →L[ℝ] E) : Prop :=
  ∃ P : space a T wall → X Ω, (∀ u x, R u x ↔ P u = x) ∧
    Differentiable ℝ (L ∘ P) ∧
    ∃ (d : Fin m → space a T wall) (U : Set (space a T wall)), IsOpen U ∧ Dense U ∧
      (∀ N ∈ 𝓝 (0 : space a T wall), ∃ u ∈ N, u ∈ U) ∧
      ∀ u ∈ U, (∃ v : Module.Basis (Fin m) ℝ E, ∀ j, v j = fderiv ℝ (L ∘ P) u (d j)) ∧
        ∃ t : E → Fin m → ℝ, Tendsto t (𝓝 (L (P u))) (𝓝 0) ∧
          Tendsto (fun y => u + ∑ k, t y k • d k) (𝓝 (L (P u))) (𝓝 u) ∧
          ∀ᶠ y in 𝓝 (L (P u)), L (P (u + ∑ k, t y k • d k)) = y

theorem pulse_variation {L : X Ω →L[ℝ] E} (hv : Variation R L)
    {P : Coeff a T wall → X Ω} (han : AnalyticOnNhd ℝ P univ)
    (hp : ∀ u, R u (P (weaken a T wall u))) : PulseVariation R L := by
  obtain ⟨Q,hQ,hd,d,U,ho,hu,he⟩ := hv
  have hq : Q = P ∘ weaken a T wall := funext fun u => (hQ _ _).mp (hp u)
  refine ⟨_,hQ,hd,d,U,ho,hu,?_,?_⟩
  · intro N hN
    obtain ⟨u,h₁,h₂⟩ := hu.inter_nhds_nonempty hN
    exact ⟨u,h₂,h₁⟩
  · intro u h
    obtain ⟨v,hv⟩ := he u h
    exact ⟨⟨v,hv⟩,local_pulses_observed (A := Coeff a T wall)
      (B := space a T wall) (weaken a T wall) hq L han u d v hv⟩

variable {ω₀ : Set Plane} {r : ℝ} {x : H Ω} {F : ℝ → H Ω} {z : Plane}
  {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ}

theorem interior_pulses (d : Interior.SmoothDomain Ω) (hsub : ω₀ ⊆ Ω)
    (hr : 0 < r) (hω : Interior.ClosedDisk z (3*r) ⊆ ω₀)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) (hx : Interior.Orthogonal Ω x)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (L : X Ω →L[ℝ] E) (hL : Function.Surjective L) :
    PulseVariation (interiorEnd Ω hr z ν a T x F) L := by
  have hv := interior_variation d hsub hr hω hν ha hat hx hf L hL
  rw [restrict_Ioo_eq_restrict_Icc] at hf
  obtain ⟨P,hP,h⟩ := interior_analytic d.wall (Interior.field Ω hr z)
    hν ha hat ((Interior.orthogonal_iff d x).mp hx) hf
  exact pulse_variation hv hP h

theorem wall_pulses (dom : Domain Ω Γ) (h : Inlet.Trace c φ)
    (ho : Inlet.Overlap p φ) (hiii : Reflection.Steering p φ)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) (hx : Interior.Orthogonal Ω x)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (L : X Ω →L[ℝ] E) (hL : Function.Surjective L) :
    PulseVariation (wallEnd p φ ν a T x F) L := by
  have hv := wall_variation dom h ho hiii hν ha hat hx hf L hL
  obtain ⟨z,_,hz⟩ := ho
  have d : Interior.SmoothDomain Ω :=
    ⟨dom.isOpen,dom.bounded,dom.nonempty,dom.simplyConnected,dom.smooth⟩
  rw [restrict_Ioo_eq_restrict_Icc] at hf
  obtain ⟨P,hP,hv'⟩ := wall_analytic dom p h ⟨z,left_ne_zero_of_mul hz⟩ hν ha hat
    ((Interior.orthogonal_iff d x).mp hx) hf
  exact pulse_variation hv hP hv'

theorem standard_pulses (dom : Domain Ω Γ) (p : Densities c)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) (hx : Interior.Orthogonal Ω x)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (L : X Ω →L[ℝ] E) (hL : Function.Surjective L) :
    PulseVariation (wallEnd p p.u ν a T x F) L :=
  wall_pulses dom (Inlet.inlet_trace p) (Inlet.standard_overlap p)
    (Reflection.standard_steering dom p) hν ha hat hx hf L hL

end SingleControl.Invisible
