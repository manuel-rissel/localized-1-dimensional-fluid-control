module
public import Boundary.WeakLifts
public import Boundary.LiftedVelocity
public import Boundary.ScheduledStart

/-!
# The controlled interval with homogeneous scalar trace

Write the vorticity as z + βζ. Its two derivatives are obtained by the
same addition. The velocity is recovered from this scalar and the two
instantaneous fluxes. At both ends all three lifts disappear. The tested
momentum equation below retains the given body force.
-/
@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped ContDiff

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {w : HarmonicLifts c}

def TraceLifts.motion (l : TraceLifts w) (α β : ℝ → ℝ) (z : ℝ → Scalar Ω)
    (t : ℝ) : H1 Ω :=
  l.velocity.recover w.mean.dom.curl_bijective (α t) (β t) (z t + β t • l.scalar.value)

structure ScalarSegment (l : TraceLifts w) (ν b T : ℝ) (F : ℝ → H Ω) (x : X Ω)
    (α β : ℝ → ℝ) where
  z : ℝ → Scalar Ω
  D : Fin 2 → ℝ → Scalar Ω
  initial : z b = curl Ω x
  continuous : ContinuousOn z (Icc b T)
  energy : ∀ i, MemLp (D i) 2 (volume.restrict (Ioo b T))
  homogeneous : ∀ᵐ t ∂volume.restrict (Ioo b T), VorticityTrace c 0 (z t) (fun i => D i t)
  momentum : ∀ φ : Plane → Vec, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∀ x, divergence φ x = 0) →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioo b T →
      (∫ t in Ioo b T, ∫ y in Ω,
        residual ν ((l.motion α β z t).val 0) (l.motion α β z t) (F t) φ χ t y) = 0

namespace ScalarSegment

variable {l : TraceLifts w} {ν b T : ℝ} {F : ℝ → H Ω} {x : X Ω} {α β : ℝ → ℝ}

omit spatialPair in
private theorem square_integrable {V : Type*} [NormedAddCommGroup V] {f : ℝ → V}
    (h : ContinuousOn f (Icc b T)) : MemLp f 2 (volume.restrict (Ioo b T)) := by
  have hm : MemLp f 2 (volume.restrict (Icc b T)) := by
    exact (memLp_two_iff_integrable_sq_norm (h.aestronglyMeasurable measurableSet_Icc)).mpr
      ((h.norm.pow 2).integrableOn_compact isCompact_Icc)
  exact hm.mono_measure (Measure.restrict_mono_set _ Ioo_subset_Icc_self)

omit spatialPair in
private theorem end_zero {a : ℝ → ℝ} (h : Continuous a) (hs : tsupport a ⊆ Icc b T) :
    a T = 0 := by
  have hi := interior_maximal ((subset_tsupport a).trans hs) h.isOpen_support
  rw [interior_Icc] at hi
  exact Function.notMem_support.mp fun hn => (lt_irrefl T) (hi hn).2

set_option maxHeartbeats 190000 in
theorem active (s : ScalarSegment l ν b T F x α β)
    (ha : Continuous α) (hb : Continuous β)
    (ka : tsupport α ⊆ Icc b T) (kb : tsupport β ⊆ Icc b T) :
    ∃ r : Free.ActiveSegment c ν b T F x α β,
      r.U T = val Ω (reconstruction w.mean.dom.curl_bijective (s.z T)) := by
  let u := l.motion α β s.z
  let vort := fun t => s.z t + β t • l.scalar.value
  have hvort : ContinuousOn vort (Icc b T) :=
    s.continuous.add (hb.continuousOn.smul (continuousOn_const (c := l.scalar.value)))
  have hpair : ContinuousOn (fun t => (α t, β t, vort t)) (Icc b T) :=
    ha.continuousOn.prodMk (hb.continuousOn.prodMk hvort)
  have hu : ContinuousOn u (Icc b T) := by
    have h := (l.velocity.continuous_recover w.mean.dom.curl_bijective).comp_continuousOn hpair
    unfold u TraceLifts.motion
    simpa only [Function.comp_def,vort] using h
  have he (t : ℝ) (hat : α t = 0) (hbt : β t = 0) :
      (u t).val 0 = val Ω (reconstruction w.mean.dom.curl_bijective (s.z t)) := by
    unfold u TraceLifts.motion
    rw [hat,hbt,zero_smul,add_zero]
    exact l.velocity.recover_zero w.mean.dom.curl_bijective (s.z t)
  have h₀ := zero_before hb kb b le_rfl
  have huv : ContinuousOn (fun t => (u t).val) (Icc b T) :=
    continuous_subtype_val.comp_continuousOn hu
  have hc : ContinuousOn (fun t => (u t).val 0) (Icc b T) :=
    (coord Ω 0).continuous.comp_continuousOn huv
  refine ⟨⟨fun t => (u t).val 0,u,vort,fun i t => s.D i t + β t • l.scalar.grad i,?_,?_,
    hc,
    square_integrable hu,fun _ _ => rfl,fun t _ => l.velocity.recover_curl w.mean.dom.curl_bijective (α t) (β t) (vort t),
    hvort,?_,fun t _ => l.velocity.recover_normal w.mean.dom.curl_bijective (α t) (β t) (vort t),?_,s.momentum⟩,
    he T (end_zero ha ka) (end_zero hb kb)⟩
  · rw [he b (zero_before ha ka b le_rfl) h₀,s.initial,reconstruction_curl]
  · simp [vort,h₀,s.initial]
  · intro i
    exact (s.energy i).add (square_integrable (f := fun t => β t • l.scalar.grad i) (hb.continuousOn.smul (continuousOn_const (c := l.scalar.grad i))))
  · filter_upwards [s.homogeneous] with t ht
    exact (l.scalar.add_zero_trace (β t) (s.z t) (fun i => s.D i t)).mpr ht

end ScalarSegment
end LocalizedBoundary
