module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TorusLaplacian
public import FlowAnalysis.MixedLinearity
public import FlowAnalysis.LocalCoreTransport
public import FlowAnalysis.PhysicalQuadratic

@[expose] public section

/-!
# Actual viscous profiles and preservation of spatial support

The negative Laplacian is formed from actual second coordinate derivatives
of the physical fields. Its smoothness, locality, real linearity, and
commutation with smooth compact periodization are proved. The canonical
quotient realization agrees with the actual smooth torus Laplacian, whose
Fourier and solenoidality properties are proved in TorusLaplacian.

Only smooth physical fields are inputs. No bounded H^m-to-H^m Stokes
operator on the whole Sobolev space is asserted.
-/

noncomputable section

namespace FlowAnalysis.ViscousProfiles

open Set Filter MeasureTheory Concentration PhysicalStress Periodization PeriodicVortices
open TorusFourier TorusSobolev TorusSmooth SmoothSobolev SobolevLens TorusSolenoidal
open TorusLaplacian CoreTransportSobolev MixedLinearity LocalCoreTransport
open scoped Topology

abbrev Plane := ℝ × ℝ

def scalarNegativeLaplacian (f : Plane → ℝ) (p : Plane) : ℝ :=
  -(directionalWord [(1, 0), (1, 0)] f p + directionalWord [(0, 1), (0, 1)] f p)

/-- The actual componentwise physical negative Laplacian. -/
def negativeLaplacian (u : Plane → Plane) (p : Plane) : Plane :=
  (scalarNegativeLaplacian (fun q => (u q).1) p,
    scalarNegativeLaplacian (fun q => (u q).2) p)

theorem scalarNegativeLaplacian_contDiff {f : Plane → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (scalarNegativeLaplacian f) :=
  ((contDiff_directionalWord hf [(1, 0), (1, 0)]).add
    (contDiff_directionalWord hf [(0, 1), (0, 1)])).neg

theorem negativeLaplacian_contDiff {u : Plane → Plane}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) : ContDiff ℝ (⊤ : ℕ∞) (negativeLaplacian u) :=
  (scalarNegativeLaplacian_contDiff hu.fst).prodMk (scalarNegativeLaplacian_contDiff hu.snd)

theorem directionalWord_periodic {f : Plane → ℝ} {L : ℝ}
    (hp : ∀ p n, f (p + shift L n) = f p) (vs : List Plane) (p : Plane) (n : Lattice) :
    directionalWord vs f (p + shift L n) = directionalWord vs f p := by
  induction vs generalizing f with
  | nil => exact hp p n
  | cons d vs ih => exact ih (directional_shift hp d)

theorem scalarNegativeLaplacian_periodic {f : Plane → ℝ} {L : ℝ}
    (hp : ∀ p n, f (p + shift L n) = f p) (p : Plane) (n : Lattice) :
    scalarNegativeLaplacian f (p + shift L n) = scalarNegativeLaplacian f p := by
  unfold scalarNegativeLaplacian
  rw [directionalWord_periodic hp, directionalWord_periodic hp]

theorem negativeLaplacian_periodic {u : Plane → Plane} {L : ℝ}
    (hp : ∀ p n, u (p + shift L n) = u p) (p : Plane) (n : Lattice) :
    negativeLaplacian u (p + shift L n) = negativeLaplacian u p :=
  Prod.ext (scalarNegativeLaplacian_periodic (f := fun q => (u q).1) (L := L)
    (fun p n => congrArg Prod.fst (hp p n)) p n)
    (scalarNegativeLaplacian_periodic (f := fun q => (u q).2) (L := L)
      (fun p n => congrArg Prod.snd (hp p n)) p n)

theorem tsupport_first_subset (u : Plane → Plane) :
    tsupport (fun p => (u p).1) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport u)
  intro p hp
  apply subset_tsupport u
  intro hz
  exact hp (congrArg Prod.fst hz)

theorem tsupport_second_subset (u : Plane → Plane) :
    tsupport (fun p => (u p).2) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport u)
  intro p hp
  apply subset_tsupport u
  intro hz
  exact hp (congrArg Prod.snd hz)

theorem scalarNegativeLaplacian_tsupport_subset (f : Plane → ℝ) :
    tsupport (scalarNegativeLaplacian f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro p hp
  by_contra hn
  have hx : directionalWord [(1, 0), (1, 0)] f p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hn (tsupport_directionalWord_subset f _ h))
  have hy : directionalWord [(0, 1), (0, 1)] f p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hn (tsupport_directionalWord_subset f _ h))
  exact hp (by simp only [scalarNegativeLaplacian, hx, hy, add_zero, neg_zero])

/-- Actual differentiation does not enlarge topological support. -/
theorem negativeLaplacian_tsupport_subset (u : Plane → Plane) :
    tsupport (negativeLaplacian u) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport u)
  intro p hp
  by_contra hn
  have hx : scalarNegativeLaplacian (fun q => (u q).1) p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hn
      (tsupport_first_subset u (scalarNegativeLaplacian_tsupport_subset _ h)))
  have hy : scalarNegativeLaplacian (fun q => (u q).2) p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hn
      (tsupport_second_subset u (scalarNegativeLaplacian_tsupport_subset _ h)))
  exact hp (Prod.ext hx hy)

theorem negativeLaplacian_hasCompactSupport {u : Plane → Plane}
    (hu : HasCompactSupport u) : HasCompactSupport (negativeLaplacian u) :=
  hu.of_isClosed_subset (isClosed_tsupport _) (negativeLaplacian_tsupport_subset u)

theorem negativeLaplacian_support_bound {u : Plane → Plane} {B : ℝ}
    (hu : ∀ p, u p ≠ 0 → ‖p‖ ≤ B) (p : Plane) (hp : negativeLaplacian u p ≠ 0) :
    ‖p‖ ≤ B := by
  have hs : tsupport u ⊆ {p | ‖p‖ ≤ B} :=
    closure_minimal (fun p hp => hu p hp) (isClosed_le continuous_norm continuous_const)
  exact hs (negativeLaplacian_tsupport_subset u (subset_tsupport _ hp))

theorem scalarNegativeLaplacian_add {f g : Plane → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    scalarNegativeLaplacian (fun p => f p + g p) =
      fun p => scalarNegativeLaplacian f p + scalarNegativeLaplacian g p := by
  funext p
  unfold scalarNegativeLaplacian
  rw [directionalWord_add hf hg, directionalWord_add hf hg]
  ring

theorem scalarNegativeLaplacian_smul {f : Plane → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℝ) :
    scalarNegativeLaplacian (fun p => c * f p) =
      fun p => c * scalarNegativeLaplacian f p := by
  have hd (vs : List Plane) : directionalWord vs (fun p => c * f p) =
      fun p => c * directionalWord vs f p := by
    simpa only [smul_eq_mul, mul_comm] using directionalWord_smul_const hf c vs
  funext p
  unfold scalarNegativeLaplacian
  rw [hd, hd]
  ring

theorem negativeLaplacian_add {u v : Plane → Plane}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    negativeLaplacian (fun p => u p + v p) =
      fun p => negativeLaplacian u p + negativeLaplacian v p := by
  funext p
  exact Prod.ext (congrFun (scalarNegativeLaplacian_add hu.fst hv.fst) p)
    (congrFun (scalarNegativeLaplacian_add hu.snd hv.snd) p)

theorem negativeLaplacian_smul {u : Plane → Plane}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (c : ℝ) :
    negativeLaplacian (fun p => c • u p) = fun p => c • negativeLaplacian u p := by
  funext p
  exact Prod.ext (congrFun (scalarNegativeLaplacian_smul hu.fst c) p)
    (congrFun (scalarNegativeLaplacian_smul hu.snd c) p)

theorem scalarNegativeLaplacian_periodize {L : ℝ} (hL : 0 < L) {f : Plane → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    scalarNegativeLaplacian (periodize L f) = periodize L (scalarNegativeLaplacian f) := by
  unfold scalarNegativeLaplacian
  rw [periodize_neg, periodize_add hL (hasCompactSupport_directionalWord hc _)
    (hasCompactSupport_directionalWord hc _), directionalWord_periodize hL hc hf,
    directionalWord_periodize hL hc hf]

/-- Actual negative Laplacians of periodized profiles are periodizations
of compact profiles with no larger support. No packet margin is needed. -/
theorem negativeLaplacian_periodize {L : ℝ} (hL : 0 < L) {u : Plane → Plane}
    (hc : HasCompactSupport u) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    negativeLaplacian (periodizeVector L u) = periodizeVector L (negativeLaplacian u) := by
  funext p
  exact Prod.ext
    (congrFun (scalarNegativeLaplacian_periodize hL (compactSupport_first hc) hu.fst) p)
    (congrFun (scalarNegativeLaplacian_periodize hL (compactSupport_second hc) hu.snd) p)

/-- Identification of the independently constructed planar and quotient
negative Laplacians through actual complexified derivative words. -/
theorem ofPeriodicPlanar_negativeLaplacian (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p) :
    ofPeriodicPlanar (negativeLaplacian u) (negativeLaplacian_contDiff hu)
      (negativeLaplacian_periodic hp) =
      negativeLaplacianSmooth (ofPeriodicPlanar u hu hp) := by
  funext i
  apply Subtype.ext
  ext q
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  fin_cases i
  · change (scalarNegativeLaplacian (fun q => (u q).1) p : ℂ) =
      -(directionalWord [(1, 0), (1, 0)] (fun q => ((u q).1 : ℂ)) p +
        directionalWord [(0, 1), (0, 1)] (fun q => ((u q).1 : ℂ)) p)
    rw [directionalWord_complexify hu.fst, directionalWord_complexify hu.fst]
    simp only [scalarNegativeLaplacian, Complex.ofReal_neg, Complex.ofReal_add]
  · change (scalarNegativeLaplacian (fun q => (u q).2) p : ℂ) =
      -(directionalWord [(1, 0), (1, 0)] (fun q => ((u q).2 : ℂ)) p +
        directionalWord [(0, 1), (0, 1)] (fun q => ((u q).2 : ℂ)) p)
    rw [directionalWord_complexify hu.snd, directionalWord_complexify hu.snd]
    simp only [scalarNegativeLaplacian, Complex.ofReal_neg, Complex.ofReal_add]

/-- The viscous profile in the genuine integer-order Sobolev space. -/
def viscousSobolev (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p) : Sobolev (m : ℝ) :=
  planarSobolev m (negativeLaplacian u) (negativeLaplacian_contDiff hu)
    (negativeLaplacian_periodic hp)

theorem viscousSobolev_eq_smooth (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p) :
    viscousSobolev m u hu hp = ofSmoothVector m
      (negativeLaplacianSmooth (ofPeriodicPlanar u hu hp)) := by
  unfold viscousSobolev planarSobolev
  rw [ofPeriodicPlanar_negativeLaplacian]

theorem viscousSobolev_congr (m : ℕ) (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hp : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) (heq : u = v) :
    viscousSobolev m u hu hp = viscousSobolev m v hv hvp := by
  subst v
  rfl

theorem projection_viscousSobolev (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p)
    (hdiv : ∀ p, divergence u p = 0) :
    projection (m : ℝ) (viscousSobolev m u hu hp) = viscousSobolev m u hu hp := by
  rw [viscousSobolev_eq_smooth]
  exact projection_negativeLaplacianSmooth m _
    (ofPeriodicPlanar_hasZeroDivergence u hu hp hdiv)

/-- The actual physical viscous profile is solenoidal whenever the
original smooth periodic physical field is solenoidal. -/
theorem negativeLaplacian_divergence (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p)
    (hdiv : ∀ p, divergence u p = 0) (p : Plane) :
    divergence (negativeLaplacian u) p = 0 := by
  have hs := negativeLaplacianSmooth_hasZeroDivergence (ofPeriodicPlanar u hu hp)
    (ofPeriodicPlanar_hasZeroDivergence u hu hp hdiv)
  rw [← ofPeriodicPlanar_negativeLaplacian] at hs
  have hh := hs p
  change pullback (divergenceScalar (ofPeriodicPlanar (negativeLaplacian u)
    (negativeLaplacian_contDiff hu) (negativeLaplacian_periodic hp))).val p = 0 at hh
  rw [ofPeriodicPlanar_divergence] at hh
  exact_mod_cast hh

theorem viscousSobolev_smul (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p) (c : ℝ) :
    viscousSobolev m (fun p => c • u p) (contDiff_const.fun_smul hu)
      (fun p n => congrArg (fun v : Plane => c • v) (hp p n)) =
      c • viscousSobolev m u hu hp := by
  unfold viscousSobolev
  rw [planarSobolev_congr m _ _ _ (contDiff_const.fun_smul (negativeLaplacian_contDiff hu)) _
    (fun p n => congrArg (fun v : Plane => c • v) (negativeLaplacian_periodic hp p n))
    (negativeLaplacian_smul hu c)]
  exact planarSobolev_smul m _ _ _ c

theorem viscousSobolev_add (m : ℕ) (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hp : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) :
    viscousSobolev m (fun p => u p + v p) (hu.add hv)
      (fun p n => congrArg₂ (· + ·) (hp p n) (hvp p n)) =
      viscousSobolev m u hu hp + viscousSobolev m v hv hvp := by
  unfold viscousSobolev
  rw [planarSobolev_congr m _ _ _
    ((negativeLaplacian_contDiff hu).add (negativeLaplacian_contDiff hv)) _
    (fun p n => congrArg₂ (· + ·) (negativeLaplacian_periodic hp p n)
      (negativeLaplacian_periodic hvp p n)) (negativeLaplacian_add hu hv)]
  exact planarSobolev_add m _ _ _ _ _ _

theorem viscousSobolev_combination3 (m : ℕ) (u₀ u₁ u₂ : Plane → Plane)
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) u₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) u₁)
    (h₂ : ContDiff ℝ (⊤ : ℕ∞) u₂)
    (hp₀ : ∀ p n, u₀ (p + shift 1 n) = u₀ p)
    (hp₁ : ∀ p n, u₁ (p + shift 1 n) = u₁ p)
    (hp₂ : ∀ p n, u₂ (p + shift 1 n) = u₂ p) (c₀ c₁ c₂ : ℝ) :
    viscousSobolev m (PhysicalQuadratic.combination3 u₀ u₁ u₂ c₀ c₁ c₂)
      (PhysicalQuadratic.combination3_contDiff h₀ h₁ h₂ c₀ c₁ c₂)
      (PhysicalQuadratic.combination3_periodic hp₀ hp₁ hp₂ c₀ c₁ c₂) =
      c₀ • viscousSobolev m u₀ h₀ hp₀ + c₁ • viscousSobolev m u₁ h₁ hp₁ +
        c₂ • viscousSobolev m u₂ h₂ hp₂ := by
  unfold PhysicalQuadratic.combination3
  rw [viscousSobolev_add m (fun p => c₀ • u₀ p + c₁ • u₁ p) (fun p => c₂ • u₂ p)
    ((contDiff_const.fun_smul h₀).add (contDiff_const.fun_smul h₁)) (contDiff_const.fun_smul h₂)
    (fun p n => congrArg₂ (· + ·)
      (congrArg (fun w : Plane => c₀ • w) (hp₀ p n))
      (congrArg (fun w : Plane => c₁ • w) (hp₁ p n)))
    (fun p n => congrArg (fun w : Plane => c₂ • w) (hp₂ p n)),
    viscousSobolev_add m (fun p => c₀ • u₀ p) (fun p => c₁ • u₁ p)
      (contDiff_const.fun_smul h₀) (contDiff_const.fun_smul h₁)
      (fun p n => congrArg (fun w : Plane => c₀ • w) (hp₀ p n))
      (fun p n => congrArg (fun w : Plane => c₁ • w) (hp₁ p n)),
    viscousSobolev_smul m u₀ h₀ hp₀ c₀, viscousSobolev_smul m u₁ h₁ hp₁ c₁,
    viscousSobolev_smul m u₂ h₂ hp₂ c₂]

end FlowAnalysis.ViscousProfiles
