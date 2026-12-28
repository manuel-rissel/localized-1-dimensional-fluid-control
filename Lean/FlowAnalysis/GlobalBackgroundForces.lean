module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.GlobalVectorCalculus
public import FlowAnalysis.ActuatorMean

@[expose] public section

/-!
# Actual projected and localized global background forces

The force Hdot + (curl U) J U is constructed as a real physical field.
Its canonical quotient realization has the claimed actual Leray
projection. Gradient annihilation, the preservation of the mean, and
the solenoidal convection mean are proved for the existing genuine
Sobolev spaces. Localization on the quotient torus is obtained from
physical derivative locality and a closed support set.
-/

noncomputable section

namespace FlowAnalysis.GlobalBackgroundForces

open Set PhysicalStress Periodization PeriodicStationarity ViscousProfiles
open GlobalVectorCalculus TorusFourier FourierLeray TorusSobolev TorusSmooth
open SmoothSobolev SobolevLens CoreTransportSobolev PhysicalQuadratic MixedLinearity
open TorusSolenoidal ActuatorMean LocalTorusForcing

abbrev Plane := ℝ × ℝ

theorem ofPeriodicPlanar_gradient (f : Plane → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hp : ∀ p n, f (p + shift 1 n) = f p) :
    ofPeriodicPlanar (planarGradient f) (planarGradient_contDiff hf)
      (planarGradient_periodic hp) = TorusWeakDivergence.gradient (ofRealPeriodic f hf hp) := by
  funext i
  apply Subtype.ext
  ext q
  obtain ⟨p, rfl⟩ := toTorus_surjective q
  fin_cases i
  · change ((fderiv ℝ f p (1, 0) : ℝ) : ℂ) =
      fderiv ℝ (fun q => (f q : ℂ)) p (1, 0)
    exact (fderiv_complexify (hf.differentiable (by simp) p) (1, 0)).symm
  · change ((fderiv ℝ f p (0, 1) : ℝ) : ℂ) =
      fderiv ℝ (fun q => (f q : ℂ)) p (0, 1)
    exact (fderiv_complexify (hf.differentiable (by simp) p) (0, 1)).symm

/-- The actual periodic physical gradient is killed by the actual full
Leray projection in every natural Sobolev order. -/
theorem projection_planarGradient (m : ℕ) (f : Plane → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hp : ∀ p n, f (p + shift 1 n) = f p) :
    projection (m : ℝ) (planarSobolev m (planarGradient f)
      (planarGradient_contDiff hf) (planarGradient_periodic hp)) = 0 := by
  apply Subtype.ext
  change leray (vectorL2 (ofPeriodicPlanar (planarGradient f)
    (planarGradient_contDiff hf) (planarGradient_periodic hp))) = 0
  rw [ofPeriodicPlanar_gradient]
  exact TorusWeakDivergence.leray_gradient (ofRealPeriodic f hf hp)

theorem planarGradient_mean_zero (m : ℕ) (f : Plane → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hp : ∀ p n, f (p + shift 1 n) = f p) :
    mean (planarSobolev m (planarGradient f)
      (planarGradient_contDiff hf) (planarGradient_periodic hp)).1 = 0 := by
  rw [← projection_mean, projection_planarGradient m f hf hp]
  exact map_zero (meanLinear (m : ℝ))

/-- A genuine physical Helmholtz decomposition with zero divergence
identifies the already defined Sobolev field with P H. -/
theorem projection_eq_of_gradient_decomposition (m : ℕ) (U H : Plane → Plane)
    (γ : Plane → ℝ) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hHp : ∀ p n, H (p + shift 1 n) = H p)
    (hγp : ∀ p n, γ (p + shift 1 n) = γ p)
    (hdiv : ∀ p, divergence U p = 0)
    (hdecomp : U = fun p => H p + planarGradient γ p) :
    projection (m : ℝ) (planarSobolev m H hH hHp) = planarSobolev m U hU hUp := by
  have heq : planarSobolev m U hU hUp =
      planarSobolev m H hH hHp + planarSobolev m (planarGradient γ)
        (planarGradient_contDiff hγ) (planarGradient_periodic hγp) := by
    calc
      _ = planarSobolev m (fun p => H p + planarGradient γ p)
        (hH.add (planarGradient_contDiff hγ))
        (fun p n => congrArg₂ (· + ·) (hHp p n) (planarGradient_periodic hγp p n)) :=
          planarSobolev_congr m _ _ _ _ _ _ hdecomp
      _ = _ := planarSobolev_add m _ _ _ _ _ _
  calc
    _ = projection (m : ℝ) (planarSobolev m U hU hUp) := by
      rw [heq, map_add, projection_planarGradient m γ hγ hγp, add_zero]
    _ = _ := projection_ofPeriodicPlanar_of_divergence_zero m U hU hUp hdiv

def vorticityForce (U : Plane → Plane) (p : Plane) : Plane :=
  planarCurl U p • quarterTurn (U p)

def eulerForce (Hdot U : Plane → Plane) (p : Plane) : Plane :=
  Hdot p + vorticityForce U p

theorem vorticityForce_contDiff {U : Plane → Plane} (hU : ContDiff ℝ (⊤ : ℕ∞) U) :
    ContDiff ℝ (⊤ : ℕ∞) (vorticityForce U) :=
  (planarCurl_contDiff hU).smul (hU.snd.neg.prodMk hU.fst)

theorem vorticityForce_periodic {U : Plane → Plane}
    (hp : ∀ p n, U (p + shift 1 n) = U p) (p : Plane) (n : Lattice) :
    vorticityForce U (p + shift 1 n) = vorticityForce U p := by
  simp only [vorticityForce, planarCurl_periodic hp, hp]

theorem eulerForce_contDiff {Hdot U : Plane → Plane}
    (hHdot : ContDiff ℝ (⊤ : ℕ∞) Hdot) (hU : ContDiff ℝ (⊤ : ℕ∞) U) :
    ContDiff ℝ (⊤ : ℕ∞) (eulerForce Hdot U) := hHdot.add (vorticityForce_contDiff hU)

theorem eulerForce_periodic {Hdot U : Plane → Plane}
    (hHp : ∀ p n, Hdot (p + shift 1 n) = Hdot p)
    (hUp : ∀ p n, U (p + shift 1 n) = U p) (p : Plane) (n : Lattice) :
    eulerForce Hdot U (p + shift 1 n) = eulerForce Hdot U p := by
  simp only [eulerForce, hHp, vorticityForce_periodic hUp]

theorem projection_vorticityForce (m : ℕ) (U : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hp : ∀ p n, U (p + shift 1 n) = U p) :
    projection (m : ℝ) (planarSobolev m (vorticityForce U)
      (vorticityForce_contDiff hU) (vorticityForce_periodic hp)) = selfConvection m U hU hp := by
  have heq : transport U U = fun p => planarGradient (kineticEnergy U) p + vorticityForce U p :=
    funext (fun p => transport_self_eq_gradient_curl (hU.differentiable (by simp) p))
  unfold selfConvection projectedTransport
  rw [planarSobolev_congr m _ _ _
    ((planarGradient_contDiff (kineticEnergy_contDiff hU)).add (vorticityForce_contDiff hU)) _
    (fun p n => congrArg₂ (· + ·)
      (planarGradient_periodic (kineticEnergy_periodic hp) p n) (vorticityForce_periodic hp p n)) heq,
    planarSobolev_add m (planarGradient (kineticEnergy U)) (vorticityForce U)
      (planarGradient_contDiff (kineticEnergy_contDiff hU)) (vorticityForce_contDiff hU)
      (planarGradient_periodic (kineticEnergy_periodic hp)) (vorticityForce_periodic hp),
    map_add, projection_planarGradient m (kineticEnergy U) (kineticEnergy_contDiff hU)
      (kineticEnergy_periodic hp), zero_add]

/-- The projected force equals the Euler residual.
The time derivative of P H is identified by the
continuous-linear-map derivative rule in the evolution interface. -/
theorem projection_eulerForce (m : ℕ) (Hdot U : Plane → Plane)
    (hHdot : ContDiff ℝ (⊤ : ℕ∞) Hdot) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (hHp : ∀ p n, Hdot (p + shift 1 n) = Hdot p)
    (hUp : ∀ p n, U (p + shift 1 n) = U p) :
    projection (m : ℝ) (planarSobolev m (eulerForce Hdot U)
      (eulerForce_contDiff hHdot hU) (eulerForce_periodic hHp hUp)) =
      projection (m : ℝ) (planarSobolev m Hdot hHdot hHp) + selfConvection m U hU hUp := by
  unfold eulerForce
  rw [planarSobolev_add m Hdot (vorticityForce U) hHdot (vorticityForce_contDiff hU)
    hHp (vorticityForce_periodic hUp), map_add, projection_vorticityForce m U hU hUp]

theorem selfConvection_mean_zero (m : ℕ) (U : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hp : ∀ p n, U (p + shift 1 n) = U p)
    (hdiv : ∀ p, divergence U p = 0) : mean (selfConvection m U hU hp).1 = 0 := by
  have h := projectedMixed_mean_zero m U U hU hU hp hp hdiv hdiv
  rw [projectedMixed_eq_transport_add m U U hU hU hp hp] at h
  change meanLinear (m : ℝ) (selfConvection m U hU hp + selfConvection m U hU hp) = 0 at h
  rw [map_add] at h
  apply PiLp.ext
  intro i
  have hi := congrArg (fun z : Coefficient => z i) h
  simp only [PiLp.add_apply, PiLp.zero_apply, meanLinear_apply] at hi
  exact add_self_eq_zero.mp hi

/-- Zero mean is proved for the physical force, before projection; the
full Leray map preserves the actual mean and does not delete it. -/
theorem eulerForce_mean_zero (m : ℕ) (Hdot U : Plane → Plane)
    (hHdot : ContDiff ℝ (⊤ : ℕ∞) Hdot) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (hHp : ∀ p n, Hdot (p + shift 1 n) = Hdot p)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hdiv : ∀ p, divergence U p = 0)
    (hmean : mean (planarSobolev m Hdot hHdot hHp).1 = 0) :
    mean (planarSobolev m (eulerForce Hdot U)
      (eulerForce_contDiff hHdot hU) (eulerForce_periodic hHp hUp)).1 = 0 := by
  rw [← projection_mean, projection_eulerForce m Hdot U hHdot hU hHp hUp]
  change meanLinear (m : ℝ) (_ + _) = 0
  rw [map_add, meanLinear_apply, meanLinear_apply, projection_mean, hmean,
    selfConvection_mean_zero m U hU hUp hdiv, add_zero]

theorem vorticityForce_tsupport_subset (U : Plane → Plane) :
    tsupport (vorticityForce U) ⊆ tsupport (planarCurl U) := by
  apply closure_minimal _ (isClosed_tsupport (planarCurl U))
  intro p hp
  by_contra hn
  have hz := image_eq_zero_of_notMem_tsupport hn
  exact hp (by simp only [vorticityForce, hz, zero_smul])

theorem eulerForce_tsupport_subset_of_decomposition
    (Hdot U H : Plane → Plane) (γ : Plane → ℝ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (hdecomp : U = fun p => H p + planarGradient γ p) :
    tsupport (eulerForce Hdot U) ⊆ tsupport Hdot ∪ tsupport H := by
  have hc := planarCurl_eq_of_gradient_decomposition hH hγ hdecomp
  apply (tsupport_add _ _).trans
  apply union_subset_union subset_rfl
  exact (vorticityForce_tsupport_subset U).trans (by rw [hc]; exact planarCurl_tsupport_subset H)

/-- A general descent lemma for topological support of the actual
continuous quotient representative. Closedness handles support boundaries. -/
theorem quotient_tsupport_subset (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hp : ∀ p n, u (p + shift 1 n) = u p)
    (K : Set Torus) (hK : IsClosed K) (hs : tsupport u ⊆ toTorus ⁻¹' K) :
    tsupport (vectorContinuous (ofPeriodicPlanar u hu hp)) ⊆ K := by
  apply closure_minimal _ hK
  intro q hq
  obtain ⟨p, rfl⟩ := toTorus_surjective q
  by_contra hn
  have hz : u p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hs h))
  apply hq
  apply PiLp.ext
  intro i
  fin_cases i
  · change ((u p).1 : ℂ) = 0
    rw [hz]
    rfl
  · change ((u p).2 : ℂ) = 0
    rw [hz]
    rfl

theorem eulerForce_quotient_tsupport_subset
    (Hdot U H : Plane → Plane) (γ : Plane → ℝ)
    (hHdot : ContDiff ℝ (⊤ : ℕ∞) Hdot) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (hHdp : ∀ p n, Hdot (p + shift 1 n) = Hdot p)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hdecomp : U = fun p => H p + planarGradient γ p)
    (K : Set Torus) (hK : IsClosed K)
    (hs : tsupport H ⊆ toTorus ⁻¹' K) (hds : tsupport Hdot ⊆ toTorus ⁻¹' K) :
    tsupport (vectorContinuous (ofPeriodicPlanar (eulerForce Hdot U)
      (eulerForce_contDiff hHdot hU) (eulerForce_periodic hHdp hUp))) ⊆ K :=
  quotient_tsupport_subset _ _ _ K hK
    ((eulerForce_tsupport_subset_of_decomposition Hdot U H γ hH hγ hdecomp).trans
      (union_subset hds hs))

theorem viscous_quotient_tsupport_subset (U H : Plane → Plane) (γ : Plane → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hdiv : ∀ p, divergence U p = 0)
    (hdecomp : U = fun p => H p + planarGradient γ p)
    (K : Set Torus) (hK : IsClosed K) (hs : tsupport H ⊆ toTorus ⁻¹' K) :
    tsupport (vectorContinuous (ofPeriodicPlanar (negativeLaplacian U)
      (negativeLaplacian_contDiff hU) (negativeLaplacian_periodic hUp))) ⊆ K :=
  quotient_tsupport_subset _ _ _ K hK
    ((negativeLaplacian_tsupport_subset_of_decomposition hU hH hγ hdiv hdecomp).trans hs)

/-- The localized representative is the actual negative Laplacian, with
its genuine zero mean and pointwise zero divergence. -/
theorem viscous_global_properties (m : ℕ) (U H : Plane → Plane) (γ : Plane → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hdiv : ∀ p, divergence U p = 0)
    (hdecomp : U = fun p => H p + planarGradient γ p)
    (K : Set Torus) (hK : IsClosed K) (hs : tsupport H ⊆ toTorus ⁻¹' K) :
    (negativeLaplacian U = fun p => negativeLaplacian H p + planarGradient (divergence H) p) ∧
    tsupport (vectorContinuous (ofPeriodicPlanar (negativeLaplacian U)
      (negativeLaplacian_contDiff hU) (negativeLaplacian_periodic hUp))) ⊆ K ∧
    mean (viscousSobolev m U hU hUp).1 = 0 ∧
    (∀ p, divergence (negativeLaplacian U) p = 0) :=
  ⟨negativeLaplacian_eq_local_representative hU hH hγ hdiv hdecomp,
    viscous_quotient_tsupport_subset U H γ hU hH hγ hUp hdiv hdecomp K hK hs,
    viscousSobolev_mean_zero m U hU hUp, negativeLaplacian_divergence U hU hUp hdiv⟩

end FlowAnalysis.GlobalBackgroundForces
