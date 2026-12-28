module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SmoothFamilyLocal
public import FlowAnalysis.PhysicalTranslatedControl

/-!
# Translation of smooth controls and their compact endpoint families

Spatial translation on the torus is isometric at every Sobolev order.
The time coefficients are kept literally unchanged. This transports
family shifts as well as the local force criterion to the translated
pair appearing in an arbitrary control region.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SmoothFamily

open Set Metric FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalTranslation PhysicalControlWords PhysicalActuatorCoefficients
open PhysicalObservations (strong)
open FamilyPhysical (direction)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {ν T : ℝ} {m : ℕ} {g : Fin 2 → SmoothField}

abbrev Plane := ℝ × ℝ

/-- The translate retains the same time interval and exceptional set.
The forcing is translated before the Leray projection is applied. -/
def translatedTrajectory {x y : Sobolev (m:ℝ)} (z : Plane)
    (w : Trajectory m ν (physicalSpan g) T x y) :
    Trajectory m ν (physicalSpan fun i => translate z (g i)) T
      (operator m z x) (operator m z y) where
  duration_nonneg := w.duration_nonneg
  state := fun t => translate z (w.state t)
  force := fun t => translate z (w.force t)
  switches := w.switches
  state_continuous := by
    simpa only [Function.comp_def,operator_realize] using
      (operator m z).continuous.comp w.state_continuous
  force_measurable := by
    simpa only [Function.comp_def,operator_realize] using
      (operator m z).continuous.comp_stronglyMeasurable w.force_measurable
  force_continuous := by
    intro t ht
    simpa only [Function.comp_def,operator_realize] using
      (operator m z).continuous.continuousAt.comp (w.force_continuous t ht)
  force_bounded := by
    obtain ⟨C,hC,hb⟩ := w.force_bounded
    refine ⟨C,hC,fun t => ?_⟩
    rw [norm_realize_translate]
    exact hb t
  force_mem := by
    intro t
    rw [physicalSpan,← PhysicalTranslatedControl.space_span]
    exact Submodule.mem_map.mpr ⟨w.force t,w.force_mem t,rfl⟩
  state_divergence := by
    intro t p
    rw [translate_divergence]
    exact w.state_divergence t (p-z)
  equation := by
    intro t ht hs
    rw [PhysicalTranslatedControl.rhs_translate]
    simpa only [operator_realize] using operator_hasDerivAt m z (w.equation t ht hs)
  initial := by rw [← operator_realize, w.initial]
  terminal := by rw [← operator_realize, w.terminal]

theorem translate_smooth (m : ℕ) (z : Plane) (x : Sobolev (m:ℝ)) (hx : x ∈ smoothStates m) :
    operator m z x ∈ smoothStates m := by
  obtain ⟨v,hv,rfl⟩ := (mem_smoothStates_iff m _).mp hx
  rw [operator_realize]
  apply realize_mem_smoothStates
  intro p
  rw [translate_divergence]
  exact hv (p-z)

def shift (m : ℕ) (z : Plane) : smoothStates m →L[ℝ] smoothStates m :=
  ((operator m z).restrictScalars ℝ).restrict (translate_smooth m z)

/-- Translation also preserves the zero mean constraint on the direction,
even when the incoming state has nonzero mean. -/
def shiftDir (m : ℕ) (z : Plane) (d : strong m) : strong m := by
  refine ⟨operator m z d.val,translate_smooth m z _ d.property.1,?_⟩
  exact (operator_momentum m z d.val).trans d.property.2

def shifted (z : Plane) (U : C(K,smoothStates m)) : C(K,smoothStates m) :=
  (ContinuousLinearMap.compLeftContinuous ℝ K (shift m z)) U

omit [CompactSpace K] in
theorem shifted_neg (z : Plane) (U : C(K,smoothStates m)) :
    shifted z (shifted (-z) U) = U := by
  ext1 p
  exact Subtype.ext (operator_neg_right m z _)

theorem shifted_dist_lt (z : Plane) {U V : C(K,smoothStates m)} {ε : ℝ} (hε : 0 < ε)
    (h : dist U V < ε) : dist (shifted z U) (shifted z V) < ε := by
  apply (ContinuousMap.dist_lt_iff hε).mpr
  intro p
  change dist (operator m z (U p).val) (operator m z (V p).val) < ε
  rw [dist_eq_norm,← map_sub,operator_norm,← dist_eq_norm]
  exact (ContinuousMap.dist_lt_iff hε).mp h p

theorem Reach.translate_by {x y : smoothStates m} (z : Plane) (h : Reach m ν g T x y) :
    Reach m ν (fun i => translate z (g i)) T (shift m z x) (shift m z y) := by
  obtain ⟨w,c,hc,hd,hs,hf⟩ := h
  refine ⟨translatedTrajectory z w,c,hc,hd,hs,?_⟩
  intro t
  change translate z (w.force t) = _
  rw [hf,map_sum]
  simp only [map_smul]

theorem translate_relates {hν : 0 < ν} (z : Plane) {U V : C(K,smoothStates m)}
    (h : (evolution K hν m g T).Relates U V) :
    (evolution K hν m (fun i => translate z (g i)) T).Relates (shifted z U) (shifted z V) := by
  intro ε hε
  obtain ⟨ρ,hρ,hstep⟩ := h ε hε
  refine ⟨ρ,hρ,?_⟩
  intro a b ha hb hab hlen U' hu
  have hu' : dist (shifted (-z) U') U < ρ := by
    have h' := shifted_dist_lt (-z) hρ hu
    have he : shifted (-z) (shifted z U) = U := by
      ext1 p
      exact Subtype.ext (operator_neg m z _)
    rwa [he] at h'
  obtain ⟨Z,hZ,hclose⟩ := hstep a b ha hb hab hlen _ hu'
  refine ⟨shifted z Z,?_,shifted_dist_lt z hε hclose⟩
  have hr : ∀ p, Reach m ν (fun i => translate z (g i)) (b-a)
      (shifted z (shifted (-z) U') p) (shifted z Z p) := fun p => (hZ p).translate_by z
  rwa [shifted_neg] at hr

theorem translate_available {hν : 0 < ν} (z : Plane) {d : strong m}
    (h : Available (evolution K hν m g T) d) :
    Available (evolution K hν m (fun i => translate z (g i)) T) (shiftDir m z d) := by
  intro U a
  have h' := translate_relates z (h (shifted (-z) U) a)
  have he : shifted z (shifted (-z) U + a • ContinuousMap.const K (direction m d)) =
      U + a • ContinuousMap.const K (direction m (shiftDir m z d)) := by
    ext1 p
    change shift m z (shift m (-z) (U p) + a p • direction m d) =
      U p + a p • direction m (shiftDir m z d)
    rw [map_add,map_smul,show shift m z (shift m (-z) (U p)) = U p from
      Subtype.ext (operator_neg_right m z _)]
    rfl
  rwa [shifted_neg,he] at h'

/-- The frequency-pair criterion is invariant under translation. -/
theorem translate_modes {hν : 0 < ν} (z : Plane) (h : ModeDirections K hν m g T) :
    ModeDirections K hν m (fun i => translate z (g i)) T := by
  intro d hd
  obtain ⟨k,hk⟩ := hd
  have hs : FamilyPhysical.OneFrequency (shiftDir m (-z) d) := by
    refine ⟨k,fun l hl hn => ?_⟩
    change TorusFourier.fourier (operator m (-z) d.val).val l = 0
    rw [operator_fourier,hk l hl hn,smul_zero]
  have ha := translate_available z (h _ hs)
  rwa [show shiftDir m z (shiftDir m (-z) d) = d from
    Subtype.ext (operator_neg_right m z _)] at ha

theorem translate_mem {hν : 0 < ν} (z : Plane)
    (hid : ∀ U, (evolution K hν m g T).Relates U U)
    (hid' : ∀ U, (evolution K hν m (fun i => translate z (g i)) T).Relates U U)
    {d : Sobolev (m:ℝ)} (h : d ∈ ambient (evolution K hν m g T) hid) :
    operator m z d ∈ ambient (evolution K hν m (fun i => translate z (g i)) T) hid' := by
  let M := ambient (evolution K hν m (fun i => translate z (g i)) T) hid'
  have hle : ambient (evolution K hν m g T) hid ≤
      M.comap ((operator m z).restrictScalars ℝ).toLinearMap := by
    apply Submodule.topologicalClosure_minimal _ _
      ((isClosed_ambient _ hid').preimage ((operator m z).restrictScalars ℝ).continuous)
    rintro _ ⟨u,hu,rfl⟩
    exact (mem_ambient_iff _ hid' (shiftDir m z u)).mpr (translate_available z hu)
  exact hle h

open LocalTorusForcing TorusFourier PhysicalMean

theorem translated_local {hν : 0 < ν} (z : Plane)
    (hid : ∀ U, (evolution K hν m g T).Relates U U)
    (hid' : ∀ U, (evolution K hν m (fun i => translate z (g i)) T).Relates U U)
    {ω : Set Torus} (hlocal : LocalForcingAvailable m (ambient (evolution K hν m g T) hid) ω) :
    LocalForcingAvailable m
      (ambient (evolution K hν m (fun i => translate z (g i)) T) hid')
      ((fun q => q - toTorus z) ⁻¹' ω) := by
  intro f hs hm
  have hs' : tsupport (quotient (translate (-z) f) (smooth _) (periodic _)) ⊆ ω := by
    let V := tsupport (quotient f (smooth _) (periodic _))
    have hpre : tsupport (quotient (translate (-z) f) (smooth _) (periodic _)) ⊆
        (fun q => q - toTorus (-z)) ⁻¹' V := by
      apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_id.sub continuous_const))
      intro q hq
      obtain ⟨p,rfl⟩ := toTorus_surjective q
      change quotient (translate (-z) f) (smooth _) (periodic _) (toTorus p) ≠ 0 at hq
      change toTorus p - toTorus (-z) ∈ V
      rw [← TorusConvolution.toTorus_sub]
      apply subset_tsupport
      rw [quotient_toTorus,translate_apply] at hq
      change quotient f (smooth _) (periodic _) (toTorus (p - -z)) ≠ 0
      rwa [quotient_toTorus]
    intro q hq
    obtain ⟨p,rfl⟩ := toTorus_surjective q
    have hh := hs (hpre hq)
    change (toTorus p - toTorus (-z)) - toTorus z ∈ ω at hh
    rwa [← TorusConvolution.toTorus_sub,← TorusConvolution.toTorus_sub,sub_neg_eq_add,
      add_sub_cancel_right] at hh
  have h := translate_mem z hid hid' (hlocal (translate (-z) f) hs' ((translate_mean _ _).trans hm))
  rwa [operator_projection,operator_realize,translate_neg_right] at h

/-- A nonempty open region giving all mean-free projected increments
for the original pair yields such a region for the translated pair. -/
theorem translate_local_region {hν : 0 < ν} (z : Plane)
    (hid : ∀ U, (evolution K hν m g T).Relates U U)
    (hid' : ∀ U, (evolution K hν m (fun i => translate z (g i)) T).Relates U U)
    (hlocal : ∃ ω : Set Torus, IsOpen ω ∧ ω.Nonempty ∧
      LocalForcingAvailable m (ambient (evolution K hν m g T) hid) ω) :
    ∃ ω : Set Torus, IsOpen ω ∧ ω.Nonempty ∧
      LocalForcingAvailable m
        (ambient (evolution K hν m (fun i => translate z (g i)) T) hid') ω := by
  obtain ⟨ω,ho,⟨q,hq⟩,hl⟩ := hlocal
  exact ⟨(fun x => x - toTorus z) ⁻¹' ω,ho.preimage (continuous_id.sub continuous_const),
    ⟨q + toTorus z,by simpa only [mem_preimage,add_sub_cancel_right] using hq⟩,
    translated_local z hid hid' hl⟩

end ControlFoundations.SmoothFamily
