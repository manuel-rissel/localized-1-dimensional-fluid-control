module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalEnergy

@[expose] public section

/-!
# Genuine derivative words and the leading transport cancellation

Every word differentiates an actual smooth periodic physical field. The
physical and quotient derivatives are identified, derivative words commute
by genuine Fourier uniqueness, and solenoidality is preserved. The leading
term in the differentiated transport energy is then removed by the proved
actual L2 cancellation. No high-order energy inequality is assumed.
-/

noncomputable section

namespace FlowAnalysis.DerivativeEnergyCancellation

open FourierLeray TorusFourier TorusSobolev TorusSmooth SmoothSobolev SobolevLens
open PhysicalStress Periodization CoreTransportSobolev TorusSolenoidal TorusDerivatives
open TorusLaplacian ViscousProfiles PhysicalEnergy Concentration

abbrev Plane := ℝ × ℝ

def planarWord (u : Plane → Plane) (js : List (Fin 2)) (p : Plane) : Plane :=
  (directionalWord (js.map DistributionAffine2D.coordinateDirection) (fun q => (u q).1) p,
    directionalWord (js.map DistributionAffine2D.coordinateDirection) (fun q => (u q).2) p)

theorem planarWord_contDiff (u : Plane → Plane) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (js : List (Fin 2)) : ContDiff ℝ (⊤ : ℕ∞) (planarWord u js) :=
  (contDiff_directionalWord hu.fst _).prodMk (contDiff_directionalWord hu.snd _)

theorem planarWord_periodic (u : Plane → Plane)
    (hp : ∀ p n, u (p + shift 1 n) = u p) (js : List (Fin 2)) (p : Plane) (n : Lattice) :
    planarWord u js (p + shift 1 n) = planarWord u js p :=
  Prod.ext (directionalWord_periodic (f := fun q => (u q).1) (L := 1)
    (fun p n => congrArg Prod.fst (hp p n)) _ p n)
    (directionalWord_periodic (f := fun q => (u q).2) (L := 1)
      (fun p n => congrArg Prod.snd (hp p n)) _ p n)

/-- Actual physical and smooth quotient derivative words agree. -/
theorem ofPeriodicPlanar_planarWord (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hp : ∀ p n, u (p + shift 1 n) = u p)
    (js : List (Fin 2)) :
    vectorDerivativeWord (ofPeriodicPlanar u hu hp) js =
      ofPeriodicPlanar (planarWord u js) (planarWord_contDiff u hu js)
        (planarWord_periodic u hp js) := by
  funext i
  apply Subtype.ext
  ext q
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  fin_cases i
  · exact congrFun (derivativeWord_ofRealPeriodic_pullback (fun q => (u q).1)
      hu.fst (fun p n => congrArg Prod.fst (hp p n)) js) p
  · exact congrFun (derivativeWord_ofRealPeriodic_pullback (fun q => (u q).2)
      hu.snd (fun p n => congrArg Prod.snd (hp p n)) js) p

theorem vectorWord_fourier (u : SmoothVector) (js : List (Fin 2)) (k : Frequency) :
    fourier (vectorL2 (vectorDerivativeWord u js)) k =
      (js.map (symbol k)).prod • fourier (vectorL2 u) k := by
  apply PiLp.ext
  intro i
  exact vectorL2_derivativeWord_fourier u js k i

/-- Uniqueness concerns the original continuous quotient fields, not merely
a separately chosen sequence of coefficients. -/
theorem smoothVector_eq_of_fourier_eq (u v : SmoothVector)
    (h : ∀ k, fourier (vectorL2 u) k = fourier (vectorL2 v) k) : u = v := by
  funext i
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply continuous_eq_zero_of_fourier_zero
  intro k
  rw [mFourierCoeff_sub, ← vectorL2_fourier_component u k i,
    ← vectorL2_fourier_component v k i, h k, sub_self]

theorem vectorWord_commute (u : SmoothVector) (js ks : List (Fin 2)) :
    vectorDerivativeWord (vectorDerivativeWord u js) ks =
      vectorDerivativeWord (vectorDerivativeWord u ks) js := by
  apply smoothVector_eq_of_fourier_eq
  intro k
  rw [vectorWord_fourier, vectorWord_fourier, vectorWord_fourier, vectorWord_fourier,
    smul_smul, smul_smul, mul_comm]

theorem vectorWord_hasZeroDivergence (u : SmoothVector) (hu : HasZeroDivergence u)
    (js : List (Fin 2)) : HasZeroDivergence (vectorDerivativeWord u js) := by
  apply hasZeroDivergence_of_frequencyDivergence_zero
  intro k
  rw [vectorWord_fourier, frequencyDivergence_smul, frequencyDivergence_eq_zero u hu, mul_zero]

theorem planarWord_divergence (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hp : ∀ p n, u (p + shift 1 n) = u p)
    (hdiv : ∀ p, PhysicalStress.divergence u p = 0) (js : List (Fin 2)) (p : Plane) :
    PhysicalStress.divergence (planarWord u js) p = 0 := by
  have hd := vectorWord_hasZeroDivergence (ofPeriodicPlanar u hu hp)
    (ofPeriodicPlanar_hasZeroDivergence u hu hp hdiv) js
  rw [ofPeriodicPlanar_planarWord u hu hp js] at hd
  have h := hd p
  change pullback (divergenceScalar (ofPeriodicPlanar (planarWord u js)
    (planarWord_contDiff u hu js) (planarWord_periodic u hp js))).val p = 0 at h
  rw [ofPeriodicPlanar_divergence] at h
  exact_mod_cast h

/-- The full Leray map can be removed from an actual derivative pairing
because the derivative of the physical solenoidal test is again solenoidal. -/
theorem projected_word_pairing (f u : SmoothVector) (hu : HasZeroDivergence u)
    (js : List (Fin 2)) :
    inner ℂ (leray (vectorL2 (vectorDerivativeWord f js)))
      (vectorL2 (vectorDerivativeWord u js)) =
      inner ℂ (vectorL2 (vectorDerivativeWord f js))
        (vectorL2 (vectorDerivativeWord u js)) := by
  rw [leray_self_adjoint, leray_vectorL2_of_divergence_zero _ (vectorWord_hasZeroDivergence u hu js)]

/-- The actual leading transport term vanishes at every derivative word.
Only the transporting physical velocity needs zero divergence here. -/
theorem leadingTransport_word_inner_zero (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (hdiv : ∀ p, PhysicalStress.divergence u p = 0) (js : List (Fin 2)) :
    inner ℂ (physicalL2 (transport u (planarWord v js))
      (transport_contDiff hu (planarWord_contDiff v hv js))
      (transport_periodic hup (planarWord_periodic v hvp js)))
      (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar v hv hvp) js)) = 0 := by
  rw [ofPeriodicPlanar_planarWord v hv hvp js]
  exact transport_inner_zero u (planarWord v js) hu (planarWord_contDiff v hv js)
    hup (planarWord_periodic v hvp js) hdiv

/-- The actual transport commutator in the genuine L2 space. -/
def transportCommutator (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) (js : List (Fin 2)) : TorusL2 :=
  vectorL2 (vectorDerivativeWord (ofPeriodicPlanar (transport u v)
    (transport_contDiff hu hv) (transport_periodic hup hvp)) js) -
  physicalL2 (transport u (planarWord v js))
    (transport_contDiff hu (planarWord_contDiff v hv js))
    (transport_periodic hup (planarWord_periodic v hvp js))

theorem transport_word_pairing_eq_commutator (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (hdiv : ∀ p, PhysicalStress.divergence u p = 0) (js : List (Fin 2)) :
    inner ℂ (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar (transport u v)
      (transport_contDiff hu hv) (transport_periodic hup hvp)) js))
      (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar v hv hvp) js)) =
      inner ℂ (transportCommutator u v hu hv hup hvp js)
        (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar v hv hvp) js)) := by
  rw [transportCommutator, inner_sub_left,
    leadingTransport_word_inner_zero u v hu hv hup hvp hdiv js, sub_zero]

theorem projected_transport_word_pairing_eq_commutator (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (hdu : ∀ p, PhysicalStress.divergence u p = 0)
    (hdv : ∀ p, PhysicalStress.divergence v p = 0) (js : List (Fin 2)) :
    inner ℂ (leray (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar (transport u v)
      (transport_contDiff hu hv) (transport_periodic hup hvp)) js)))
      (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar v hv hvp) js)) =
      inner ℂ (transportCommutator u v hu hv hup hvp js)
        (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar v hv hvp) js)) := by
  rw [projected_word_pairing _ _ (ofPeriodicPlanar_hasZeroDivergence v hv hvp hdv) js]
  exact transport_word_pairing_eq_commutator u v hu hv hup hvp hdu js

end FlowAnalysis.DerivativeEnergyCancellation
