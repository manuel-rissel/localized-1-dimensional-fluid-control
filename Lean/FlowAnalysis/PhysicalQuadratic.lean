module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MixedLinearity

@[expose] public section

/-!
# Polynomial identities for actual projected physical convection

The arguments remain genuine smooth real periodic physical fields. The
output is their actual quotient/Sobolev realization followed by the actual
Leray projection. All linearity identities are proved from actual Frechet
derivatives before passing to H^m. In particular, no everywhere-defined or
bounded bilinear convection map on the whole Sobolev space is asserted.

The three-field expansion identifies the exact mixed terms left when the
three actual diagonal interactions vanish. Stationarity is an explicit
premise of the final specialized identity, not built into the operator.
-/

noncomputable section

namespace FlowAnalysis.PhysicalQuadratic

open TorusFourier TorusSobolev TorusSmooth SmoothSobolev SobolevLens
open PhysicalStress Periodization CoreTransportSobolev MixedLinearity

abbrev Plane := ℝ × ℝ

/-- Unsymmetrized actual transport, projected only after physical
differentiation, quotient descent and Sobolev realization. -/
def projectedTransport (m : ℕ) (U w : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p) : Sobolev (m : ℝ) :=
  projection (m : ℝ) (planarSobolev m (transport U w)
    (transport_contDiff hU hw) (transport_periodic hUp hwp))

/-- The actual projected self convection of a smooth periodic field. -/
def selfConvection (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p) : Sobolev (m : ℝ) :=
  projectedTransport m u u hu hu hp hp

theorem selfConvection_congr (m : ℕ) (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) (heq : u = v) :
    selfConvection m u hu hup = selfConvection m v hv hvp := by
  subst v
  rfl

theorem transport_add_left (u v w : Plane → Plane) (p : Plane) :
    transport (fun q => u q + v q) w p = transport u w p + transport v w p := by
  exact (fderiv ℝ w p).map_add (u p) (v p)

theorem transport_add_right {U u v : Plane → Plane}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (p : Plane) :
    transport U (fun q => u q + v q) p = transport U u p + transport U v p := by
  change (fderiv ℝ (u + v) p) (U p) = _
  rw [fderiv_add (hu p) (hv p), add_apply]
  rfl

theorem transport_smul_left (U w : Plane → Plane) (c : ℝ) (p : Plane) :
    transport (fun q => c • U q) w p = c • transport U w p := by
  exact (fderiv ℝ w p).map_smul c (U p)

theorem transport_smul_right {U w : Plane → Plane}
    (hw : Differentiable ℝ w) (c : ℝ) (p : Plane) :
    transport U (fun q => c • w q) p = c • transport U w p := by
  change (fderiv ℝ (c • w) p) (U p) = _
  rw [fderiv_const_smul (hw p), smul_apply]
  rfl

theorem projectedTransport_add_left (m : ℕ) (u v w : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p) :
    projectedTransport m (fun p => u p + v p) w (hu.add hv) hw
      (fun p n => congrArg₂ (· + ·) (hup p n) (hvp p n)) hwp =
      projectedTransport m u w hu hw hup hwp + projectedTransport m v w hv hw hvp hwp := by
  unfold projectedTransport
  rw [planarSobolev_congr m _ _ _
    ((transport_contDiff hu hw).add (transport_contDiff hv hw)) _
    (fun p n => congrArg₂ (· + ·) (transport_periodic hup hwp p n)
      (transport_periodic hvp hwp p n))
    (funext (transport_add_left u v w))]
  rw [planarSobolev_add]
  exact (projection (m : ℝ)).map_add _ _

theorem projectedTransport_add_right (m : ℕ) (U u v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) :
    projectedTransport m U (fun p => u p + v p) hU (hu.add hv) hUp
      (fun p n => congrArg₂ (· + ·) (hup p n) (hvp p n)) =
      projectedTransport m U u hU hu hUp hup + projectedTransport m U v hU hv hUp hvp := by
  unfold projectedTransport
  rw [planarSobolev_congr m _ _ _
    ((transport_contDiff hU hu).add (transport_contDiff hU hv)) _
    (fun p n => congrArg₂ (· + ·) (transport_periodic hUp hup p n)
      (transport_periodic hUp hvp p n))
    (funext (transport_add_right (hu.differentiable (by simp))
      (hv.differentiable (by simp))))]
  rw [planarSobolev_add]
  exact (projection (m : ℝ)).map_add _ _

theorem projectedTransport_smul_left (m : ℕ) (U w : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p) (c : ℝ) :
    projectedTransport m (fun p => c • U p) w (contDiff_const.fun_smul hU) hw
      (fun p n => congrArg (fun v : Plane => c • v) (hUp p n)) hwp =
      c • projectedTransport m U w hU hw hUp hwp := by
  unfold projectedTransport
  rw [planarSobolev_congr m _ _ _ (contDiff_const.fun_smul (transport_contDiff hU hw)) _
    (fun p n => congrArg (fun v : Plane => c • v) (transport_periodic hUp hwp p n))
    (funext (transport_smul_left U w c))]
  rw [planarSobolev_smul]
  exact ((projection (m : ℝ)).restrictScalars ℝ).map_smul c _

theorem projectedTransport_smul_right (m : ℕ) (U w : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p) (c : ℝ) :
    projectedTransport m U (fun p => c • w p) hU (contDiff_const.fun_smul hw)
      hUp (fun p n => congrArg (fun v : Plane => c • v) (hwp p n)) =
      c • projectedTransport m U w hU hw hUp hwp := by
  unfold projectedTransport
  rw [planarSobolev_congr m _ _ _ (contDiff_const.fun_smul (transport_contDiff hU hw)) _
    (fun p n => congrArg (fun v : Plane => c • v) (transport_periodic hUp hwp p n))
    (funext (transport_smul_right (hw.differentiable (by simp)) c))]
  rw [planarSobolev_smul]
  exact ((projection (m : ℝ)).restrictScalars ℝ).map_smul c _

/-- The independently defined mixed operator is the sum of the two actual
ordered projected transports. -/
theorem projectedMixed_eq_transport_add (m : ℕ) (U w : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p) :
    projectedMixed m U w hU hw hUp hwp =
      projectedTransport m U w hU hw hUp hwp + projectedTransport m w U hw hU hwp hUp := by
  unfold projectedMixed physicalMixed projectedTransport
  rw [planarSobolev_add]
  exact (projection (m : ℝ)).map_add _ _

theorem selfConvection_smul (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p) (c : ℝ) :
    selfConvection m (fun p => c • u p) (contDiff_const.fun_smul hu)
      (fun p n => congrArg (fun v : Plane => c • v) (hp p n)) =
      c ^ 2 • selfConvection m u hu hp := by
  unfold selfConvection
  rw [projectedTransport_smul_left, projectedTransport_smul_right, smul_smul, pow_two]

theorem selfConvection_add (m : ℕ) (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) :
    selfConvection m (fun p => u p + v p) (hu.add hv)
      (fun p n => congrArg₂ (· + ·) (hup p n) (hvp p n)) =
      selfConvection m u hu hup + projectedMixed m u v hu hv hup hvp +
        selfConvection m v hv hvp := by
  unfold selfConvection
  rw [projectedTransport_add_left m u v (fun p => u p + v p) hu hv (hu.add hv)
    hup hvp (fun p n => congrArg₂ (· + ·) (hup p n) (hvp p n)),
    projectedTransport_add_right m u u v hu hu hv hup hup hvp,
    projectedTransport_add_right m v u v hv hu hv hvp hup hvp,
    projectedMixed_eq_transport_add m u v hu hv hup hvp]
  abel

theorem projectedMixed_add_left (m : ℕ) (u v w : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p) :
    projectedMixed m (fun p => u p + v p) w (hu.add hv) hw
      (fun p n => congrArg₂ (· + ·) (hup p n) (hvp p n)) hwp =
      projectedMixed m u w hu hw hup hwp + projectedMixed m v w hv hw hvp hwp := by
  rw [projectedMixed_comm, projectedMixed_add_right,
    projectedMixed_comm m w u, projectedMixed_comm m w v]

theorem projectedMixed_smul_both (m : ℕ) (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) (c d : ℝ) :
    projectedMixed m (fun p => c • u p) (fun p => d • v p)
      (contDiff_const.fun_smul hu) (contDiff_const.fun_smul hv)
      (fun p n => congrArg (fun w : Plane => c • w) (hup p n))
      (fun p n => congrArg (fun w : Plane => d • w) (hvp p n)) =
      (c * d) • projectedMixed m u v hu hv hup hvp := by
  rw [projectedMixed_smul_left, projectedMixed_smul_right, smul_smul]

theorem selfConvection_smul_add (m : ℕ) (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) (c d : ℝ) :
    selfConvection m (fun p => c • u p + d • v p)
      ((contDiff_const.fun_smul hu).add (contDiff_const.fun_smul hv))
      (fun p n => congrArg₂ (· + ·)
        (congrArg (fun w : Plane => c • w) (hup p n))
        (congrArg (fun w : Plane => d • w) (hvp p n))) =
      c ^ 2 • selfConvection m u hu hup +
        (c * d) • projectedMixed m u v hu hv hup hvp + d ^ 2 • selfConvection m v hv hvp := by
  rw [selfConvection_add m (fun p => c • u p) (fun p => d • v p)
    (contDiff_const.fun_smul hu) (contDiff_const.fun_smul hv)
    (fun p n => congrArg (fun w : Plane => c • w) (hup p n))
    (fun p n => congrArg (fun w : Plane => d • w) (hvp p n)),
    selfConvection_smul m u hu hup c, selfConvection_smul m v hv hvp d,
    projectedMixed_smul_both m u v hu hv hup hvp c d]

/-- Physical three-profile linear combination, defined before its
projected quadratic expansion is proved. -/
def combination3 (u₀ u₁ u₂ : Plane → Plane) (c₀ c₁ c₂ : ℝ) (p : Plane) : Plane :=
  c₀ • u₀ p + c₁ • u₁ p + c₂ • u₂ p

theorem combination3_contDiff {u₀ u₁ u₂ : Plane → Plane}
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) u₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) u₁)
    (h₂ : ContDiff ℝ (⊤ : ℕ∞) u₂) (c₀ c₁ c₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (combination3 u₀ u₁ u₂ c₀ c₁ c₂) :=
  ((contDiff_const.fun_smul h₀).add (contDiff_const.fun_smul h₁)).add (contDiff_const.fun_smul h₂)

theorem combination3_periodic {u₀ u₁ u₂ : Plane → Plane}
    (hp₀ : ∀ p n, u₀ (p + shift 1 n) = u₀ p)
    (hp₁ : ∀ p n, u₁ (p + shift 1 n) = u₁ p)
    (hp₂ : ∀ p n, u₂ (p + shift 1 n) = u₂ p) (c₀ c₁ c₂ : ℝ)
    (p : Plane) (n : Lattice) :
    combination3 u₀ u₁ u₂ c₀ c₁ c₂ (p + shift 1 n) = combination3 u₀ u₁ u₂ c₀ c₁ c₂ p := by
  simp only [combination3, hp₀, hp₁, hp₂]

theorem planarSobolev_combination3 (m : ℕ) (u₀ u₁ u₂ : Plane → Plane)
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) u₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) u₁)
    (h₂ : ContDiff ℝ (⊤ : ℕ∞) u₂)
    (hp₀ : ∀ p n, u₀ (p + shift 1 n) = u₀ p)
    (hp₁ : ∀ p n, u₁ (p + shift 1 n) = u₁ p)
    (hp₂ : ∀ p n, u₂ (p + shift 1 n) = u₂ p) (c₀ c₁ c₂ : ℝ) :
    planarSobolev m (combination3 u₀ u₁ u₂ c₀ c₁ c₂)
      (combination3_contDiff h₀ h₁ h₂ c₀ c₁ c₂)
      (combination3_periodic hp₀ hp₁ hp₂ c₀ c₁ c₂) =
      c₀ • planarSobolev m u₀ h₀ hp₀ + c₁ • planarSobolev m u₁ h₁ hp₁ +
        c₂ • planarSobolev m u₂ h₂ hp₂ := by
  unfold combination3
  rw [planarSobolev_add m (fun p => c₀ • u₀ p + c₁ • u₁ p) (fun p => c₂ • u₂ p)
    ((contDiff_const.fun_smul h₀).add (contDiff_const.fun_smul h₁)) (contDiff_const.fun_smul h₂)
    (fun p n => congrArg₂ (· + ·)
      (congrArg (fun w : Plane => c₀ • w) (hp₀ p n))
      (congrArg (fun w : Plane => c₁ • w) (hp₁ p n)))
    (fun p n => congrArg (fun w : Plane => c₂ • w) (hp₂ p n)),
    planarSobolev_add m (fun p => c₀ • u₀ p) (fun p => c₁ • u₁ p)
      (contDiff_const.fun_smul h₀) (contDiff_const.fun_smul h₁)
      (fun p n => congrArg (fun w : Plane => c₀ • w) (hp₀ p n))
      (fun p n => congrArg (fun w : Plane => c₁ • w) (hp₁ p n)),
    planarSobolev_smul m u₀ h₀ hp₀ c₀, planarSobolev_smul m u₁ h₁ hp₁ c₁,
    planarSobolev_smul m u₂ h₂ hp₂ c₂]

/-- Exact physical quadratic expansion, with no stationarity hypothesis.
The three mixed terms have coefficient c_i*c_j and no extra factor two. -/
theorem selfConvection_combination3 (m : ℕ) (u₀ u₁ u₂ : Plane → Plane)
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) u₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) u₁)
    (h₂ : ContDiff ℝ (⊤ : ℕ∞) u₂)
    (hp₀ : ∀ p n, u₀ (p + shift 1 n) = u₀ p)
    (hp₁ : ∀ p n, u₁ (p + shift 1 n) = u₁ p)
    (hp₂ : ∀ p n, u₂ (p + shift 1 n) = u₂ p) (c₀ c₁ c₂ : ℝ) :
    selfConvection m (combination3 u₀ u₁ u₂ c₀ c₁ c₂)
      (combination3_contDiff h₀ h₁ h₂ c₀ c₁ c₂)
      (combination3_periodic hp₀ hp₁ hp₂ c₀ c₁ c₂) =
      c₀ ^ 2 • selfConvection m u₀ h₀ hp₀ +
      c₁ ^ 2 • selfConvection m u₁ h₁ hp₁ +
      c₂ ^ 2 • selfConvection m u₂ h₂ hp₂ +
      (c₀ * c₁) • projectedMixed m u₀ u₁ h₀ h₁ hp₀ hp₁ +
      (c₀ * c₂) • projectedMixed m u₀ u₂ h₀ h₂ hp₀ hp₂ +
      (c₁ * c₂) • projectedMixed m u₁ u₂ h₁ h₂ hp₁ hp₂ := by
  unfold combination3
  rw [selfConvection_add m (fun p => c₀ • u₀ p + c₁ • u₁ p) (fun p => c₂ • u₂ p)
    ((contDiff_const.fun_smul h₀).add (contDiff_const.fun_smul h₁)) (contDiff_const.fun_smul h₂)
    (fun p n => congrArg₂ (· + ·)
      (congrArg (fun w : Plane => c₀ • w) (hp₀ p n))
      (congrArg (fun w : Plane => c₁ • w) (hp₁ p n)))
    (fun p n => congrArg (fun w : Plane => c₂ • w) (hp₂ p n)),
    selfConvection_smul_add m u₀ u₁ h₀ h₁ hp₀ hp₁ c₀ c₁,
    selfConvection_smul m u₂ h₂ hp₂ c₂,
    projectedMixed_add_left m (fun p => c₀ • u₀ p) (fun p => c₁ • u₁ p) (fun p => c₂ • u₂ p)
      (contDiff_const.fun_smul h₀) (contDiff_const.fun_smul h₁) (contDiff_const.fun_smul h₂)
      (fun p n => congrArg (fun w : Plane => c₀ • w) (hp₀ p n))
      (fun p n => congrArg (fun w : Plane => c₁ • w) (hp₁ p n))
      (fun p n => congrArg (fun w : Plane => c₂ • w) (hp₂ p n)),
    projectedMixed_smul_both m u₀ u₂ h₀ h₂ hp₀ hp₂ c₀ c₂,
    projectedMixed_smul_both m u₁ u₂ h₁ h₂ hp₁ hp₂ c₁ c₂]
  abel

/-- When the three genuine projected diagonals vanish, the complete
quadratic convection belongs to the three actual mixed directions. -/
theorem selfConvection_combination3_of_stationary (m : ℕ) (u₀ u₁ u₂ : Plane → Plane)
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) u₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) u₁)
    (h₂ : ContDiff ℝ (⊤ : ℕ∞) u₂)
    (hp₀ : ∀ p n, u₀ (p + shift 1 n) = u₀ p)
    (hp₁ : ∀ p n, u₁ (p + shift 1 n) = u₁ p)
    (hp₂ : ∀ p n, u₂ (p + shift 1 n) = u₂ p)
    (hs₀ : selfConvection m u₀ h₀ hp₀ = 0)
    (hs₁ : selfConvection m u₁ h₁ hp₁ = 0)
    (hs₂ : selfConvection m u₂ h₂ hp₂ = 0) (c₀ c₁ c₂ : ℝ) :
    selfConvection m (combination3 u₀ u₁ u₂ c₀ c₁ c₂)
      (combination3_contDiff h₀ h₁ h₂ c₀ c₁ c₂)
      (combination3_periodic hp₀ hp₁ hp₂ c₀ c₁ c₂) =
      (c₀ * c₁) • projectedMixed m u₀ u₁ h₀ h₁ hp₀ hp₁ +
      (c₀ * c₂) • projectedMixed m u₀ u₂ h₀ h₂ hp₀ hp₂ +
      (c₁ * c₂) • projectedMixed m u₁ u₂ h₁ h₂ hp₁ hp₂ := by
  rw [selfConvection_combination3 m u₀ u₁ u₂ h₀ h₁ h₂ hp₀ hp₁ hp₂ c₀ c₁ c₂, hs₀, hs₁, hs₂]
  simp only [smul_zero, zero_add]

/-- Every signed actual mixed interaction is a negative actual quadratic
diagonal of a real combination of two stationary smooth physical fields. -/
theorem signed_mixed_representation (m : ℕ) (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (hsu : selfConvection m u hu hup = 0) (hsv : selfConvection m v hv hvp = 0)
    (c : ℝ) :
    ∃ a b : ℝ, -selfConvection m (fun p => a • u p + b • v p)
      ((contDiff_const.fun_smul hu).add (contDiff_const.fun_smul hv))
      (fun p n => congrArg₂ (· + ·)
        (congrArg (fun w : Plane => a • w) (hup p n))
        (congrArg (fun w : Plane => b • w) (hvp p n))) =
      c • projectedMixed m u v hu hv hup hvp := by
  by_cases hc : 0 ≤ c
  · refine ⟨Real.sqrt c, -Real.sqrt c, ?_⟩
    rw [selfConvection_smul_add m u v hu hv hup hvp (Real.sqrt c) (-Real.sqrt c), hsu, hsv]
    simp only [smul_zero, zero_add, add_zero, ← neg_smul]
    congr 1
    nlinarith [Real.sq_sqrt hc]
  · refine ⟨Real.sqrt (-c), Real.sqrt (-c), ?_⟩
    rw [selfConvection_smul_add m u v hu hv hup hvp (Real.sqrt (-c)) (Real.sqrt (-c)), hsu, hsv]
    simp only [smul_zero, zero_add, add_zero, ← neg_smul]
    congr 1
    nlinarith [Real.sq_sqrt (neg_nonneg.mpr (le_of_not_ge hc))]

end FlowAnalysis.PhysicalQuadratic
