module
public import Boundary.GreenFormula
public import Boundary.GreenProduct
public import Boundary.Lifts
public import Boundary.Lift
public import Boundary.StreamJet
public import Boundary.VorticityLift

/-!
# From the two classical fields to the Sobolev boundary conditions

Use Green's formula with each of the two harmonic streams. Their
Sobolev representatives have the prescribed normal traces. In particular
the fields used in the viscous problem agree with the velocities in
the transport construction.
-/
@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial MeasureTheory
open scoped ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Chart Ω Γ}

omit spatialPair in
theorem Switched.Stream.Realizes.weak_flux {s : Switched.Stream} {P : ℝ → ℝ × ℝ}
    (h : s.Realizes c P) (dom : Domain Ω Γ)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    (hp : Continuous P) (hs : tsupport P ⊆ Icc (1:ℝ) 4)
    {u : H Ω} (hu : ⇑u =ᵐ[volume.restrict Ω] fun x => vector (Extension.field s.ψ x))
    (q : Plane → ℝ) (hq : ContDiff ℝ ∞ q) (hk : HasCompactSupport q) :
    (∫ x in Ω, ⟪gradient q x, u x⟫_ℝ) = ∫ y in Ioo (0:ℝ) 5, q (c.ξ y) * (P y).1 := by
  have hz : ∀ y ∉ Icc (1:ℝ) 4, P y = 0 :=
    fun y hy => image_eq_zero_of_notMem_tsupport (mt (@hs y) hy)
  refine Eq.trans ?_ (Green.formula dom ht (Extension.field_smooth s.smooth)
    hp.fst.continuousOn (fun y hy => by simp [hz y hy]) h.flux
    (fun _ hx hout => Green.defining_tangent h hz hx hout dom) q hq hk)
  apply integral_congr_ae
  filter_upwards [hu] with x he
  rw [he,Green.flux_density s hq]

structure TraceLifts (w : HarmonicLifts c) where
  velocity : Lifts c
  first_ae : ⇑(velocity.first.val 0) =ᵐ[volume.restrict Ω]
    fun x => vector (Extension.field w.first.ψ x)
  second_ae : ⇑(velocity.second.val 0) =ᵐ[volume.restrict Ω]
    fun x => vector (Extension.field (w.first.second w.mean.meanStream).ψ x)
  scalar : VorticityLift c

theorem HarmonicLifts.trace_lifts (w : HarmonicLifts c) (dom : Domain Ω Γ)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y)) :
    Nonempty (TraceLifts w) := by
  obtain ⟨j,hj,hj'⟩ := w.first.jet dom w.first_trace.harmonic
  obtain ⟨k,hk,hk'⟩ := (w.first.second w.mean.meanStream).jet dom w.second_trace.harmonic
  obtain ⟨l⟩ := dom.vorticity_lift ht
  refine ⟨⟨⟨j,k,?_,?_,hj,hk⟩,hj',hk',l⟩⟩
  · intro q hq hq'
    simpa only [one_smul,zero_smul,add_zero] using
      w.first_trace.weak_flux dom ht GatePair.P₁_smooth.continuous GatePair.P₁_localized hj' q hq hq'
  · intro q hq hq'
    simpa only [zero_smul,one_smul,zero_add] using
      w.second_trace.weak_flux dom ht GatePair.P₂_smooth.continuous GatePair.P₂_localized hk' q hq hq'

end LocalizedBoundary
