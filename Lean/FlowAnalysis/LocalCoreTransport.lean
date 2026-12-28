module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TranslatedInteractions

@[expose] public section

/-!
# Exact transport in a constant-velocity core

The full physical symmetrized transport contains both `(U dot grad) w` and
`(w dot grad) U`. If the background is locally constant near the entire
topological support of the injected field, the second term vanishes and
the first is the constant-direction derivative everywhere. Outside the
topological support the derivative of the injected field is zero as well;
the proof therefore includes boundary points and does not drop a coupling
term by a support heuristic.

The module also treats actual periodic fields and actual moving translates.
It does not identify these physical trajectories with controlled
Navier--Stokes solutions or assert their dynamic availability.
-/

noncomputable section

namespace FlowAnalysis.LocalCoreTransport

open Set Filter PhysicalStress Periodization PeriodicVortices TranslatedInteractions
open scoped Topology

abbrev Plane := ℝ × ℝ

/-- Actual derivative locality eliminates the background coupling on the
support, and the zero value of the injected field eliminates it elsewhere. -/
theorem reverse_transport_eq_zero {U w : Plane → Plane} {c : Plane}
    (hcore : ∀ p ∈ tsupport w, U =ᶠ[𝓝 p] fun _ => c) (p : Plane) :
    transport w U p = 0 := by
  by_cases hp : p ∈ tsupport w
  · change fderiv ℝ U p (w p) = 0
    rw [(hcore p hp).fderiv_eq, fderiv_const_apply]
    rfl
  · change fderiv ℝ U p (w p) = 0
    rw [image_eq_zero_of_notMem_tsupport hp, map_zero]

/-- The leading transport is globally the constant-direction derivative.
Outside the support, both directional derivatives vanish. -/
theorem transport_eq_directional {U w : Plane → Plane} {c : Plane}
    (hcore : ∀ p ∈ tsupport w, U =ᶠ[𝓝 p] fun _ => c) (p : Plane) :
    transport U w p = fderiv ℝ w p c := by
  by_cases hp : p ∈ tsupport w
  · change fderiv ℝ w p (U p) = _
    rw [(hcore p hp).eq_of_nhds]
  · change fderiv ℝ w p (U p) = _
    rw [fderiv_of_notMem_tsupport ℝ hp]
    rfl

/-- The complete unprojected linearized coupling has the passive-transport
form exactly on a genuine constant core. -/
theorem mixedTransport_of_locally_constant_on_tsupport {U w : Plane → Plane}
    {c : Plane} (hcore : ∀ p ∈ tsupport w, U =ᶠ[𝓝 p] fun _ => c) (p : Plane) :
    transport U w p + transport w U p = fderiv ℝ w p c := by
  rw [transport_eq_directional hcore, reverse_transport_eq_zero hcore, add_zero]

/-- Equality with a constant on an open neighborhood gives the exact local
germ needed at every support point, including its boundary. -/
theorem locally_constant_on_tsupport_of_open {U w : Plane → Plane} {C : Set Plane}
    {c : Plane} (hC : IsOpen C) (hs : tsupport w ⊆ C)
    (hU : EqOn U (fun _ => c) C) :
    ∀ p ∈ tsupport w, U =ᶠ[𝓝 p] fun _ => c := by
  intro p hp
  filter_upwards [hC.mem_nhds (hs hp)] with q hq
  exact hU hq

theorem mixedTransport_of_constant_on_open {U w : Plane → Plane} {C : Set Plane}
    {c : Plane} (hC : IsOpen C) (hs : tsupport w ⊆ C)
    (hU : EqOn U (fun _ => c) C) (p : Plane) :
    transport U w p + transport w U p = fderiv ℝ w p c :=
  mixedTransport_of_locally_constant_on_tsupport
    (locally_constant_on_tsupport_of_open hC hs hU) p

/-- A periodic scalar factor can be pulled through the actual lattice sum.
This does not use the distinct small-packet product identity. -/
theorem periodize_periodic_mul (L : ℝ) (U f : Plane → ℝ)
    (hU : ∀ p n, U (p + shift L n) = U p) (p : Plane) :
    periodize L (fun q => U q * f q) p = U p * periodize L f p := by
  unfold periodize
  simp_rw [hU]
  exact (mul_finsum (fun n : Lattice => f (p + shift L n)) (U p)).symm

theorem periodize_mul_periodic (L : ℝ) (f U : Plane → ℝ)
    (hU : ∀ p n, U (p + shift L n) = U p) (p : Plane) :
    periodize L (fun q => f q * U q) p = periodize L f p * U p := by
  simpa only [mul_comm] using periodize_periodic_mul L U f hU p

theorem compactSupport_first {w : Plane → Plane} (hc : HasCompactSupport w) :
    HasCompactSupport (fun p => (w p).1) := hc.comp_left (g := Prod.fst) rfl

theorem compactSupport_second {w : Plane → Plane} (hc : HasCompactSupport w) :
    HasCompactSupport (fun p => (w p).2) := hc.comp_left (g := Prod.snd) rfl

theorem periodizeVector_contDiff_of_compact {L : ℝ} (hL : 0 < L)
    {w : Plane → Plane} (hc : HasCompactSupport w)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    ContDiff ℝ (⊤ : ℕ∞) (periodizeVector L w) :=
  (contDiff_periodize hL (compactSupport_first hc) hw.fst).prodMk
    (contDiff_periodize hL (compactSupport_second hc) hw.snd)

theorem fderiv_first_apply {w : Plane → Plane} {p : Plane}
    (hw : DifferentiableAt ℝ w p) (d : Plane) :
    fderiv ℝ (fun q => (w q).1) p d = (fderiv ℝ w p d).1 := by
  simp only [fderiv.fst hw, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']

theorem fderiv_second_apply {w : Plane → Plane} {p : Plane}
    (hw : DifferentiableAt ℝ w p) (d : Plane) :
    fderiv ℝ (fun q => (w q).2) p d = (fderiv ℝ w p d).2 := by
  simp only [fderiv.snd hw, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']

/-- Actual vector differentiation commutes with compactly supported
periodization. The direction is held fixed while differentiating. -/
theorem fderiv_periodizeVector_apply {L : ℝ} (hL : 0 < L)
    {w : Plane → Plane} (hc : HasCompactSupport w)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (p d : Plane) :
    fderiv ℝ (periodizeVector L w) p d =
      periodizeVector L (fun q => fderiv ℝ w q d) p := by
  have hwp := (periodizeVector_contDiff_of_compact hL hc hw).differentiable (by simp) p
  have hwd := hw.differentiable (by simp)
  ext
  · rw [← fderiv_first_apply hwp]
    change fderiv ℝ (periodize L (fun q => (w q).1)) p d = _
    rw [fderiv_periodize_apply hL (compactSupport_first hc) hw.fst]
    change periodize L (fun q => fderiv ℝ (fun r => (w r).1) q d) p =
      periodize L (fun q => (fderiv ℝ w q d).1) p
    apply congrArg (fun f : Plane → ℝ => periodize L f p)
    funext q
    exact fderiv_first_apply (hwd q) d
  · rw [← fderiv_second_apply hwp]
    change fderiv ℝ (periodize L (fun q => (w q).2)) p d = _
    rw [fderiv_periodize_apply hL (compactSupport_second hc) hw.snd]
    change periodize L (fun q => fderiv ℝ (fun r => (w r).2) q d) p =
      periodize L (fun q => (fderiv ℝ w q d).2) p
    apply congrArg (fun f : Plane → ℝ => periodize L f p)
    funext q
    exact fderiv_second_apply (hwd q) d

/-- A periodic background transports a periodized compact field by the
periodization of the genuine planar transport. -/
theorem transport_periodize_right {L : ℝ} (hL : 0 < L)
    {U w : Plane → Plane} (hc : HasCompactSupport w)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hU : ∀ p n, U (p + shift L n) = U p) (p : Plane) :
    transport U (periodizeVector L w) p = periodizeVector L (transport U w) p := by
  rw [transport, fderiv_periodizeVector_apply hL hc hw]
  ext
  · unfold periodizeVector periodize
    apply finsum_congr
    intro n
    change (fderiv ℝ w (p + shift L n) (U p)).1 =
      (fderiv ℝ w (p + shift L n) (U (p + shift L n))).1
    rw [hU]
  · unfold periodizeVector periodize
    apply finsum_congr
    intro n
    change (fderiv ℝ w (p + shift L n) (U p)).2 =
      (fderiv ℝ w (p + shift L n) (U (p + shift L n))).2
    rw [hU]

/-- A derivative of a periodic scalar field evaluated on a periodized
compact vector field is the actual periodization of the corresponding
planar derivative. -/
theorem fderiv_apply_periodizeVector {L : ℝ} (hL : 0 < L)
    (F : Plane → ℝ) {w : Plane → Plane} (hc : HasCompactSupport w)
    (hF : ∀ p n, F (p + shift L n) = F p) (p : Plane) :
    fderiv ℝ F p (periodizeVector L w p) =
      periodize L (fun q => fderiv ℝ F q (w q)) p := by
  have heq : (fun q => fderiv ℝ F q (w q)) = fun q =>
      (w q).1 * directional F (1, 0) q + (w q).2 * directional F (0, 1) q := by
    funext q
    exact clm_apply_coordinates (fderiv ℝ F q) (w q)
  have hfirst : HasCompactSupport (fun q => (w q).1 * directional F (1, 0) q) :=
    (compactSupport_first hc).mul_right
  have hsecond : HasCompactSupport (fun q => (w q).2 * directional F (0, 1) q) :=
    (compactSupport_second hc).mul_right
  rw [heq, periodize_add hL hfirst hsecond]
  change _ = periodize L (fun q => (w q).1 * directional F (1, 0) q) p +
    periodize L (fun q => (w q).2 * directional F (0, 1) q) p
  rw [periodize_mul_periodic L _ _ (directional_shift hF (1, 0)),
    periodize_mul_periodic L _ _ (directional_shift hF (0, 1))]
  exact clm_apply_coordinates (fderiv ℝ F p) (periodizeVector L w p)

/-- The second, genuinely coupled transport term also commutes with
periodization. Its cancellation is subsequently proved from the core. -/
theorem transport_periodize_left {L : ℝ} (hL : 0 < L)
    {U w : Plane → Plane} (hc : HasCompactSupport w)
    (hUd : Differentiable ℝ U)
    (hU : ∀ p n, U (p + shift L n) = U p) (p : Plane) :
    transport (periodizeVector L w) U p = periodizeVector L (transport w U) p := by
  ext
  · change (fderiv ℝ U p (periodizeVector L w p)).1 = _
    rw [← fderiv_first_apply (hUd p),
      fderiv_apply_periodizeVector hL (fun q => (U q).1) hc
        (fun q n => congrArg Prod.fst (hU q n))]
    change periodize L (fun q => fderiv ℝ (fun r => (U r).1) q (w q)) p =
      periodize L (fun q => (fderiv ℝ U q (w q)).1) p
    apply congrArg (fun f : Plane → ℝ => periodize L f p)
    funext q
    exact fderiv_first_apply (hUd q) (w q)
  · change (fderiv ℝ U p (periodizeVector L w p)).2 = _
    rw [← fderiv_second_apply (hUd p),
      fderiv_apply_periodizeVector hL (fun q => (U q).2) hc
        (fun q n => congrArg Prod.snd (hU q n))]
    change periodize L (fun q => fderiv ℝ (fun r => (U r).2) q (w q)) p =
      periodize L (fun q => (fderiv ℝ U q (w q)).2) p
    apply congrArg (fun f : Plane → ℝ => periodize L f p)
    funext q
    exact fderiv_second_apply (hUd q) (w q)

/-- Local constancy on the compact planar support suffices for the actual
periodic field, provided the background is periodic. No compact support on
the whole plane is asserted for the periodic extension. -/
theorem mixedTransport_periodic_of_planar_core {L : ℝ} (hL : 0 < L)
    {U w : Plane → Plane} {c : Plane} (hc : HasCompactSupport w)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hUd : Differentiable ℝ U)
    (hU : ∀ p n, U (p + shift L n) = U p)
    (hcore : ∀ p ∈ tsupport w, U =ᶠ[𝓝 p] fun _ => c) (p : Plane) :
    transport U (periodizeVector L w) p + transport (periodizeVector L w) U p =
      fderiv ℝ (periodizeVector L w) p c := by
  rw [transport_periodize_right hL hc hw hU, transport_periodize_left hL hc hUd hU,
    fderiv_periodizeVector_apply hL hc hw]
  have hfirst : transport U w = fun q => fderiv ℝ w q c :=
    funext (transport_eq_directional hcore)
  have hsecond : transport w U = fun _ => 0 := funext (reverse_transport_eq_zero hcore)
  rw [hfirst, hsecond]
  simp [periodizeVector, periodize]

theorem mixedTransport_periodic_of_constant_on_open {L : ℝ} (hL : 0 < L)
    {U w : Plane → Plane} {C : Set Plane} {c : Plane} (hc : HasCompactSupport w)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hUd : Differentiable ℝ U)
    (hU : ∀ p n, U (p + shift L n) = U p)
    (hC : IsOpen C) (hs : tsupport w ⊆ C) (hcore : EqOn U (fun _ => c) C)
    (p : Plane) :
    transport U (periodizeVector L w) p + transport (periodizeVector L w) U p =
      fderiv ℝ (periodizeVector L w) p c :=
  mixedTransport_periodic_of_planar_core hL hc hw hUd hU
    (locally_constant_on_tsupport_of_open hC hs hcore) p

/-- A genuine scalar time derivative of a moving planar translate. -/
theorem hasDerivAt_moving_translate {u : Plane → Plane} {q : ℝ → Plane}
    {q' : Plane} {t : ℝ} (hu : Differentiable ℝ u) (hq : HasDerivAt q q' t)
    (p : Plane) :
    HasDerivAt (fun r => u (p - q r)) (-fderiv ℝ u (p - q t) q') t := by
  simpa only [Function.comp_def, map_neg] using
    (hu (p - q t)).hasFDerivAt.comp_hasDerivAt t (hq.const_sub p)

/-- The same time derivative expressed using the derivative of the current
translated field, rather than the untranslated field at a shifted point. -/
theorem hasDerivAt_moving_translate_directional {u : Plane → Plane} {q : ℝ → Plane}
    {q' : Plane} {t : ℝ} (hu : Differentiable ℝ u) (hq : HasDerivAt q q' t)
    (p : Plane) :
    HasDerivAt (fun r => TranslatedInteractions.translate (q r) u p)
      (-fderiv ℝ (TranslatedInteractions.translate (q t) u) p q') t := by
  rw [fderiv_translate]
  exact hasDerivAt_moving_translate hu hq p

/-- The exact physical transport equation for a moving translate. The
background is only required to be constant near the current support. -/
theorem moving_translate_solves_full_transport {u : Plane → Plane}
    {q : ℝ → Plane} {q' : Plane} {t : ℝ} (hu : Differentiable ℝ u)
    (hq : HasDerivAt q q' t) (U : Plane → Plane)
    (hcore : ∀ p ∈ tsupport (TranslatedInteractions.translate (q t) u), U =ᶠ[𝓝 p] fun _ => q')
    (p : Plane) :
    deriv (fun r => TranslatedInteractions.translate (q r) u p) t +
      transport U (TranslatedInteractions.translate (q t) u) p + transport (TranslatedInteractions.translate (q t) u) U p = 0 := by
  rw [(hasDerivAt_moving_translate_directional hu hq p).deriv]
  rw [add_assoc, mixedTransport_of_locally_constant_on_tsupport hcore p]
  exact neg_add_cancel _

/-- Compact support of the actual translated planar seed, with no claim
of compact support for its periodic extension on the entire plane. -/
theorem translated_seed_hasCompactSupport {R : ℝ} (hR : 0 < R) (c : Plane) :
    HasCompactSupport (TranslatedInteractions.translate c (Cutoff.smallW R)) :=
  (isCompact_closedBall c R).of_isClosed_subset (isClosed_tsupport _)
    (translated_seed_tsupport_subset_closedBall hR c)

theorem centeredVortex_transport_of_planar_core {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    {U : Plane → Plane} {c q : Plane} (hUd : Differentiable ℝ U)
    (hU : ∀ p n, U (p + shift L n) = U p)
    (hcore : ∀ p ∈ tsupport (TranslatedInteractions.translate q (Cutoff.smallW R)),
      U =ᶠ[𝓝 p] fun _ => c) (p : Plane) :
    transport U (centeredVortex L R q) p + transport (centeredVortex L R q) U p =
      fderiv ℝ (centeredVortex L R q) p c :=
  mixedTransport_periodic_of_planar_core hL (translated_seed_hasCompactSupport hR q)
    (translate_contDiff q (Cutoff.smallW_contDiff R)) hUd hU hcore p

theorem centeredVortex_transport_of_constant_on_open {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) {U : Plane → Plane} {C : Set Plane} {c q : Plane}
    (hUd : Differentiable ℝ U) (hU : ∀ p n, U (p + shift L n) = U p)
    (hC : IsOpen C) (hs : tsupport (TranslatedInteractions.translate q (Cutoff.smallW R)) ⊆ C)
    (hcore : EqOn U (fun _ => c) C) (p : Plane) :
    transport U (centeredVortex L R q) p + transport (centeredVortex L R q) U p =
      fderiv ℝ (centeredVortex L R q) p c :=
  centeredVortex_transport_of_planar_core hL hR hUd hU
    (locally_constant_on_tsupport_of_open hC hs hcore) p

/-- The actual periodic vortex has the expected time derivative under a
differentiable motion of its physical center. -/
theorem hasDerivAt_centeredVortex {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    {q : ℝ → Plane} {q' : Plane} {t : ℝ} (hq : HasDerivAt q q' t) (p : Plane) :
    HasDerivAt (fun r => centeredVortex L R (q r) p)
      (-fderiv ℝ (centeredVortex L R (q t)) p q') t := by
  simp_rw [centeredVortex_eq_translate]
  exact hasDerivAt_moving_translate_directional
    ((periodizeVector_contDiff_of_compact hL (Cutoff.smallW_hasCompactSupport hR)
      (Cutoff.smallW_contDiff R)).differentiable (by simp)) hq p

/-- The full physical linearized transport equation holds for the actual
periodic moving vortex under a constant core on its compact planar seed. -/
theorem moving_centeredVortex_solves_full_transport {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    {q : ℝ → Plane} {q' : Plane} {t : ℝ} (hq : HasDerivAt q q' t)
    (U : Plane → Plane) (hUd : Differentiable ℝ U)
    (hU : ∀ p n, U (p + shift L n) = U p)
    (hcore : ∀ p ∈ tsupport (TranslatedInteractions.translate (q t) (Cutoff.smallW R)),
      U =ᶠ[𝓝 p] fun _ => q') (p : Plane) :
    deriv (fun r => centeredVortex L R (q r) p) t +
      transport U (centeredVortex L R (q t)) p +
      transport (centeredVortex L R (q t)) U p = 0 := by
  rw [(hasDerivAt_centeredVortex hL hR hq p).deriv, add_assoc,
    centeredVortex_transport_of_planar_core hL hR hUd hU hcore p]
  exact neg_add_cancel _

end FlowAnalysis.LocalCoreTransport
