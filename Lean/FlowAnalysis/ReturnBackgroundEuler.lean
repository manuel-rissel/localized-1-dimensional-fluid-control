module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ReturnBackgroundSource
public import FlowAnalysis.SmoothBackgroundEvolution

@[expose] public section

/-!
# The actual localized Euler forcing of the constructed return velocity

The physical force is the actual time derivative of the localized source
plus curl U times J U.  The source-to-velocity projection identity and the
canonical gradient decomposition are proved in ReturnBackgroundSource.
Joint smoothness supplies genuine Sobolev time derivatives.  No Euler
equation, force mean, or support assertion is supplied as a hypothesis.
-/

noncomputable section

namespace FlowAnalysis.ReturnBackgroundEuler

open Set Filter Periodization LocalTorusForcing TorusFourier TorusSobolev TorusSmooth SobolevLens
open CoreTransportSobolev GlobalVectorCalculus GlobalBackgroundForces GlobalBackgroundEvolution
open PhysicalQuadratic ReturnCharacteristicData ReturnCharacteristicBackground ReturnBackgroundSource
open scoped Topology

abbrev Plane := ℝ × ℝ

variable {ω : Set Torus}

def force (d : Data ω) : ℝ → Plane → Plane := backgroundForce (source d) (U d)

theorem force_formula (d : Data ω) (t : ℝ) (x : Plane) :
    force d t x = timeDerivative (source d) t x + planarCurl (U d t) x • quarterTurn (U d t x) :=
  rfl

theorem force_smooth (d : Data ω) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (force d)) := by
  have ht : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (timeDerivative (source d))) :=
    (ContinuousLinearMap.apply ℝ Plane ((1, 0) : ℝ × Plane)).contDiff.comp
      ((source_smooth d).fderiv_right (by simp))
  let u : CanonicalLinearizedProjection.Family :=
    ⟨U d, U_contDiff d, U_periodic d⟩
  have hc := CanonicalLinearizedProjection.curl_joint_smooth u
  exact ht.add (hc.smul ((U_contDiff d).snd.neg.prodMk (U_contDiff d).fst))

theorem force_slice_smooth (d : Data ω) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (force d t) := slice_contDiff _ (force_smooth d) t

theorem force_periodic (d : Data ω) (t : ℝ) (x : Plane) (k : Lattice) :
    force d t (x + shift 1 k) = force d t x :=
  backgroundForce_periodic (source d) (U d) (source_smooth d)
    (source_periodic d) (U_periodic d) t x k

def velocitySobolev (d : Data ω) (m : ℕ) (t : ℝ) : Sobolev (m : ℝ) :=
  planarSobolev m (U d t) (U_slice_contDiff d t) (U_periodic d t)

def forceSobolev (d : Data ω) (m : ℕ) (t : ℝ) : Sobolev (m : ℝ) :=
  planarSobolev m (force d t) (force_slice_smooth d t) (force_periodic d t)

theorem velocitySobolev_contDiff (d : Data ω) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (velocitySobolev d m) :=
  SmoothSobolevFamily.contDiff_planarSobolev m (U d) (U_contDiff d) (U_periodic d)

theorem forceSobolev_contDiff (d : Data ω) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (forceSobolev d m) :=
  SmoothSobolevFamily.contDiff_planarSobolev m (force d) (force_smooth d) (force_periodic d)

theorem force_mean_zero (d : Data ω) (m : ℕ) (t : ℝ) : mean (forceSobolev d m t).1 = 0 :=
  SmoothBackgroundEvolution.backgroundForce_mean_zero m (source d) (U d)
    (source_smooth d) (U_slice_contDiff d) (source_periodic d) (U_periodic d)
    (U_divergence d) t (source_mean_zero d m)

/-- The derivative is a genuine H^m derivative of the actual return velocity. -/
theorem velocity_hasDerivAt (d : Data ω) (m : ℕ) (t : ℝ) :
    HasDerivAt (velocitySobolev d m)
      (projection (m : ℝ) (forceSobolev d m t) -
        selfConvection m (U d t) (U_slice_contDiff d t) (U_periodic d t)) t :=
  SmoothBackgroundEvolution.backgroundForce_hasDerivAt_projected_euler
    m (source d) (U d) (potential d) (source_smooth d) (U_slice_contDiff d)
    (potential_smooth d) (source_periodic d) (U_periodic d) (potential_periodic d)
    (U_divergence d) (U_decomposition d) t

theorem projected_euler_equation (d : Data ω) (m : ℕ) (t : ℝ) :
    deriv (velocitySobolev d m) t +
      selfConvection m (U d t) (U_slice_contDiff d t) (U_periodic d t) =
        projection (m : ℝ) (forceSobolev d m t) := by
  rw [(velocity_hasDerivAt d m t).deriv]
  exact sub_add_cancel _ _

theorem force_tsupport (d : Data ω) (t : ℝ) :
    tsupport (force d t) ⊆ toTorus ⁻¹' backgroundRegion d :=
  (eulerForce_tsupport_subset_of_decomposition (timeDerivative (source d) t) (U d t)
    (source d t) (potential d t) (source_slice_smooth d t) (potential_smooth d t)
    (U_decomposition d t)).trans (union_subset
      (timeDerivative_tsupport_subset (source d) (source_smooth d) _
        ((wordRegion_closed d.word).preimage toTorus_continuous) (source_tsupport d) t)
      (source_tsupport d t))

theorem force_quotient_tsupport (d : Data ω) (t : ℝ) :
    tsupport (vectorContinuous (ofPeriodicPlanar (force d t)
      (force_slice_smooth d t) (force_periodic d t))) ⊆ backgroundRegion d :=
  quotient_tsupport_subset _ _ _ _ (wordRegion_closed d.word) (force_tsupport d t)

theorem force_localized (d : Data ω) (t : ℝ) :
    tsupport (vectorContinuous (ofPeriodicPlanar (force d t)
      (force_slice_smooth d t) (force_periodic d t))) ⊆ ω :=
  (force_quotient_tsupport d t).trans (backgroundRegion_subset d)

def timeRegion (d : Data ω) : Set ℝ := tsupport (source d) ∪ tsupport (U d)

theorem timeRegion_closed (d : Data ω) : IsClosed (timeRegion d) :=
  isClosed_closure.union isClosed_closure

theorem timeRegion_subset (d : Data ω) : timeRegion d ⊆ Ioo (0 : ℝ) 1 :=
  union_subset (source_time_tsupport d) (U_tsupport_subset d)

theorem timeRegion_compact (d : Data ω) : IsCompact (timeRegion d) :=
  isCompact_Icc.of_isClosed_subset (timeRegion_closed d)
    ((timeRegion_subset d).trans Ioo_subset_Icc_self)

theorem force_time_tsupport (d : Data ω) : tsupport (force d) ⊆ timeRegion d := by
  apply closure_minimal _ (timeRegion_closed d)
  intro t ht
  by_contra hn
  have hh : source d =ᶠ[𝓝 t] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => hn (Or.inl h))
  have hu : U d t = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (Or.inr h))
  apply ht
  funext x
  have he : (fun s => source d s x) =ᶠ[𝓝 t] fun _ => (0 : Plane) :=
    hh.mono (fun _ h => congrFun h x)
  have hd : timeDerivative (source d) t x = 0 := by
    rw [timeDerivative_eq_deriv (source d) (source_smooth d)]
    simpa only [deriv_const] using he.deriv_eq
  simp [force_formula, hd, hu, quarterTurn]

theorem force_hasCompactSupport (d : Data ω) : HasCompactSupport (force d) :=
  (timeRegion_compact d).of_isClosed_subset isClosed_closure (force_time_tsupport d)

theorem force_joint_tsupport (d : Data ω) :
    tsupport (Function.uncurry (force d)) ⊆
      timeRegion d ×ˢ (toTorus ⁻¹' backgroundRegion d) := by
  apply closure_minimal _ ((timeRegion_closed d).prod
    ((wordRegion_closed d.word).preimage toTorus_continuous))
  rintro ⟨t, x⟩ h
  constructor
  · apply force_time_tsupport d
    apply subset_tsupport
    intro hz
    exact h (congrFun hz x)
  · exact force_tsupport d t (subset_tsupport _ h)

/-- The background, its localized source, and its Euler force are all idle
on fixed neighborhoods of both endpoints. -/
theorem exists_common_idle_interval (d : Data ω) (a : ℝ) (ha : a = 0 ∨ a = 1) :
    ∃ l r : ℝ, a ∈ Ioo l r ∧
      ∀ t ∈ Ioo l r, source d t = 0 ∧ U d t = 0 ∧ force d t = 0 := by
  have hn : a ∉ timeRegion d := by
    intro h
    have hi := timeRegion_subset d h
    rcases ha with rfl | rfl <;> simp at hi
  obtain ⟨l, r, ha, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((timeRegion_closed d).isOpen_compl.mem_nhds hn)
  refine ⟨l, r, ha, fun t ht => ?_⟩
  exact ⟨image_eq_zero_of_notMem_tsupport (fun h => hs ht (Or.inl h)),
    image_eq_zero_of_notMem_tsupport (fun h => hs ht (Or.inr h)),
    image_eq_zero_of_notMem_tsupport (fun h => hs ht (force_time_tsupport d h))⟩

end FlowAnalysis.ReturnBackgroundEuler
