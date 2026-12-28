module
public import SingleControl.ConeWallData

/-! # Identification with the prescribed normal and scalar trace problem -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 550000
open Planar.ArcControl Planar.WallData
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {h : Domain Ω Γ}
  {ν K T M : ℝ} {r₀ : Scalar Ω} {r : ℝ → Scalar Ω} {R F : ℝ → H Ω}
  {Z u : ℝ → H1 Ω} {N φ : ℝ → Plane → ℝ}
  {g : Signals c T} {f : Lp (H Ω) 2 (time T)} {l : VelocityInterpolation Ω K}

def normalPart (Z : ℝ → H1 Ω) (t : ℝ) : H Ω := (Z t).val 0

/-- Direct identification of the physical vorticity equation by its
prescribed normal velocity and by the scalar trace modulo $H^1_0$. -/
theorem physical_flux
    (a : Planar.WallData.Solution h ν T F N φ r₀ r R u)
    (hz : ∀ t ∈ Icc 0 T, IsPotential h (N t) (Z t))
    (ho : ∀ᵐ t ∂time T, OnWall c (φ t))
    (hq : ∀ᵐ t ∂time T, ⇑(g t) =ᵐ[Inlet.ds c] φ t ∘ c.ξ) :
    StrongFlux h ν (normalPart Z) F g r R := by
  refine ⟨a.continuous,a.dissipation,?_,?_⟩
  · filter_upwards [a.trace,ho,hq] with t ht ht' hq' using green_of_extension ht ht' hq'
  refine a.transport.elim ?_
  intro P hP
  refine ⟨P,?_,hP.2⟩
  filter_upwards [hP.1,ae_restrict_mem measurableSet_Icc] with t ht hi
  have hv : (u t).val 0 = recovered h r t + normalPart Z t := by
    rw [(hz t hi).recover (a.normal t hi) (a.curl t hi),add_comm]
    rfl
  filter_upwards [ht,Lp.coeFn_add (recovered h r t) (normalPart Z t)] with x hx hx'
  exact hx.trans (by rw [hv,hx',Pi.add_apply])

theorem physical_agreement
    (a : Planar.WallData.Solution h ν T F N φ r₀ r R u)
    (hz : ∀ t ∈ Icc 0 T, IsPotential h (N t) (Z t))
    (ho : ∀ᵐ t ∂time T, OnWall c (φ t))
    (hq : ∀ᵐ t ∂time T, ⇑(g t) =ᵐ[Inlet.ds c] φ t ∘ c.ξ)
    (hf : ⇑f =ᵐ[time T] F) (hb : Velocity T M (normalPart Z)) (hM : 0 ≤ M) (hν : 0 < ν)
    {w : V Ω T} {U : ℝ → H Ω}
    (b : Solution l ν (val Ω (reconstruction h.curl_bijective r₀))
      (normalPart Z) f (wallSignal h c T g) w U) :
    (∀ t ∈ Icc 0 T, (u t).val 0 = U t + normalPart Z t) ∧
      ⇑w =ᵐ[time T] fun t => reconstruction h.curl_bijective (r t) := by
  have he : val Ω (reconstruction h.curl_bijective r₀) = recovered h r 0 :=
    congrArg (fun s => val Ω (reconstruction h.curl_bijective s)) a.initial.symm
  have ha := (physical_flux a hz ho hq).agreement hf hb hM hν (he ▸ b)
  refine ⟨fun t ht => ?_,ha.2⟩
  rw [ha.1 ht,(hz t ht).recover (a.normal t ht) (a.curl t ht),add_comm]
  rfl
end SingleControl.Cone.Rough
