module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.Hodge
public import Boundary.PullbackConstruction
public import Boundary.UnconditionalLifts
public import Boundary.BalanceTube
public import Boundary.Gluing
public import Boundary.FinalRegularity
public import Boundary.ScheduledEndpoints
public import Boundary.GeometricInputs
public import Boundary.PairedEscape

/-!
# The two-profile boundary theorem

A chart and the two profiles are constructed once, before the viscosity,
force and target are specified. Both free intervals are proved. The
comparison on the compressed interval starts at the curl of the free
solution in the limit as the duration of the controls tends to zero.
-/
@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Metric Filter MeasureTheory Spatial
open scoped Topology

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Transport from a common initial vorticity is now defined by iteration.
No affine terminal family or changes of variables have to be supplied. -/
def transported {flow : SteadyFlow c} {S : ℝ}
    {s : TestSpace Ω} {R : E →L[ℝ] TestSpace Ω} {a : E →ᵃ[ℝ] (Plane → ℝ)}
    (fields : SwitchedStreams flow S) (hd : Characteristics.Coordinates flow S)
    (ha : InflowProgram flow S s R a) (w₀ : Vorticity Ω) : ℕ → E →ᵃ[ℝ] Vorticity Ω :=
  (fields.fields.geometry hd).terminal hd w₀ (a := a)
    (fun q => ⟨(ha.smooth q).continuous,ha.support q⟩)

set_option maxHeartbeats 1800000 in
theorem HarmonicLifts.estimates [FiniteDimensional ℝ E] (lifts : HarmonicLifts c) {ν T Δ : ℝ} {u₀ : H Ω}
    {F : ℝ → H Ω} {P : X Ω →L[ℝ] E}
    (dom : Domain Ω Γ) (hp : c.WallPair) (hc : c.Embedded)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    (hν : 0 < ν) (hΔ : 0 < Δ) (hT : Δ < T)
    (hu₀ : u₀ ∈ Solenoidal Ω) (hF : MemLp F 2 (volume.restrict (Icc 0 T))) :
    EvolutionEstimates lifts.flow ν T Δ u₀ F (reconstruction dom.curl_bijective).toContinuousLinearMap P := by
  refine ⟨(dom.free_interval c hν hΔ hT hF u₀).continuation hΔ hT dom.curl_bijective hF,?_⟩
  intro b hb s R r hr S hS a ha
  have hd : Characteristics.Coordinates lifts.flow S :=
    ⟨dom.isOpen,dom.bounded.isCompact_closure,dom.nonempty,ha.reach,hS⟩
  have hpos := (sub_pos.mpr hT).trans hb.1
  have hFb := hF.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hb.2.le))
  obtain ⟨w,hw⟩ := dom.free_prefix c hν hpos u₀ hu₀ F hFb
  let w₀ := curl Ω (w b)
  let fields := lifts.switched (lifts.pullbacks S)
  let Y := transported fields hd ha w₀
  have hreg : ∀ q, Continuous (a q) ∧ tsupport (a q) ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4) :=
    fun q => ⟨(ha.smooth q).continuous,ha.support q⟩
  have cells : CharacteristicData lifts.flow S a Y :=
    ⟨hd,hreg,(fields.fields.geometry hd).cells hd w₀ hreg⟩
  refine ⟨Y,cells.estimates,?_⟩
  intro n hn α β hs
  obtain ⟨l⟩ := lifts.trace_lifts dom ht
  obtain ⟨U,hu⟩ := l.scheduled_endpoints hν hpos hS hFb hs w r
  refine ⟨U,?_,?_⟩
  · filter_upwards [hu,hw.join dom.isOpen hpos hS hFb,self_mem_nhdsWithin] with δ hu' hj hδ
    intro p
    obtain ⟨z,_,hz⟩ := hu' p
    have ht := (hs δ hδ).1 p
    obtain ⟨r',hr'⟩ := z.active ht.smooth_left.continuous ht.smooth_right.continuous
      ht.support_left ht.support_right
    rw [← hz,← hr']
    exact hj _ _ ht.smooth_left.continuous ht.smooth_right.continuous
      ht.support_left ht.support_right r'
  intro p
  obtain ⟨z,v,hm⟩ := matched_family (l := l) (a := α) (d := fun δ => β δ (p δ))
    (u := fun δ => U δ (p δ)) w hν hS hpos hFb (by
      filter_upwards [hu,self_mem_nhdsWithin] with δ h hδ
      have ht := (hs δ hδ).1 (p δ)
      exact ⟨ht.smooth_left.continuous,ht.smooth_right.continuous,h (p δ)⟩)
  obtain ⟨D,i,o,hpart⟩ := parts_family (a := fun δ => a (p δ)) (n := n) hν hS hpos hFb
    (fun δ hδ => (hs δ hδ).1 (p δ)) (fun δ => ha.smooth (p δ)) (fun δ => ha.support (p δ)) hm
  refine comparison_tube hν hS hpos hFb (hw.start_curl hpos hS) hm ?_
  intro m hbound
  have he := lifts.escape ht hp hc l.scalar hS hn
  obtain ⟨hrev,hwin⟩ := geometric_inputs l hν hd ha.joint.continuous hreg hn he hs p
    (w₀ := fun δ => w (b-δ*S)) hpart hbound
  let d' := fields.fields.geometry hd
  exact geometric_comparison dom.thin_velocity hν hS hpos hFb (hw.start_curl hpos hS) hpart hbound
    (fun x δ => d'.terminal hd x hreg n (p δ))
    (fun x y δ => d'.terminal_contraction hd hreg x y n (p δ))
    (program_bounds d' hd hreg ha.joint.continuous l.scalar n p) hrev hwin

/-- Choose the chart and both harmonic lifts once, then solve the
evolution for each viscosity and each prescribed body force. -/
theorem analytic_inputs : AnalyticInputs := by
  intro Ω Γ dom
  obtain ⟨c,huniform,hor,hp,hc,lifts,_⟩ := dom.fixed_lifts
  refine ⟨c,dom.elliptic,lifts.flow,huniform,?_⟩
  intro ν T hν _ u₀ hu F hF Δ hΔ hdT k P
  exact lifts.estimates dom hp hc (fun y hy => by rw [huniform y]; exact hor y hy) hν hΔ hdT hu hF

omit spatialPair in
/-- The two wall profiles on a simply connected domain give approximation
and exact finite-dimensional observations at any fixed positive viscosity,
with the prescribed force acting on the entire interval. -/
theorem paired_boundary_control : @PairedBoundaryControl GatePair.symmetric :=
  @paired_boundary_control_of_analyticInputs GatePair.symmetric rfl (@analytic_inputs GatePair.symmetric)

end LocalizedBoundary
