module

public import Planar.InteriorProof.Autonomous
public import Planar.InteriorProof.Conservation
public import Planar.InteriorProof.TransportMean

/-!
# Circulation of the constant return

The pullback preserves the integral, and the nonlocal correction pairs
a solenoidal velocity with a gradient. Its integral therefore vanishes.
-/
@[expose] public noncomputable section
namespace Planar.Interior.Transport
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
variable {Ω Γ D : Set Plane} {dom : Domain Ω Γ}

theorem corrected (u : tests dom D) :
    ∃ C : Scalar Ω →L[ℝ] Scalar Ω,
      (∀ f : Scalar Ω, ⇑(C f) =ᵐ[volume.restrict Ω] fun x =>
        fderiv ℝ (planarLap (Tests.stream u)) x
          (vectorEquiv.symm (val Ω (reconstruction dom.curl_bijective f) x))) ∧
      ∀ f t, HasDerivAt (fun r => (solution u).pull.P (-r) ((solution u).m.ev.U r f))
        ((solution u).pull.P (-t) (C ((solution u).m.ev.U t f))) t := by
  obtain ⟨C,hC⟩ := Tests.correction_operator dom (planarLap_smooth (Tests.smooth u))
  have he (f) : C f = (solution u).m.ev.correction f :=
    Lp.ext ((hC f).trans ((solution u).correction f).symm)
  refine ⟨C,hC,?_⟩
  intro f t
  rw [he]
  exact (solution u).moving f t

theorem linearized_curl (u : tests dom D) (t : ℝ) (v : X Ω) :
    curl Ω (linearized u t v) = (solution u).m.ev.U t (curl Ω v) :=
  curl_reconstruction dom.curl_bijective _

theorem linearized_circulation (u : tests dom D) (t : ℝ) (v : X Ω) :
    circulation (linearized u t v) = circulation v := by
  obtain ⟨C,hC,hd⟩ := corrected u
  rw [circulation,circulation,linearized_curl]
  exact integral_evolution dom (solution u).pull C (correction_zero u C hC)
    (solution u).m.ev.U (solution u).m.ev.zero hd _ t

end Planar.Interior.Transport
