module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.Harmonic
public import ScalarForcing.MixedTest
public import ControlFoundations.PressureGrid
public import ControlFoundations.ExteriorRigidity
public import FlowAnalysis.ProjectedFlowAccessibility
public import FlowAnalysis.PhysicalTranslation
public import FlowAnalysis.TranslatedInteractions
public import ScalarForcing.SymBump

/-!
# Moving by translated pressure probes

One fixed bump and arbitrarily small changes of its center suffice to
span the tangent plane at an observation point outside the support.
The plane, the bump and its size are fixed before testing any covector.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.HarmonicSpanning
open Set MeasureTheory Filter FlowAnalysis TorusFourier LocalTorusForcing
open ProjectedFlowAccessibility TorusFlowCharts PeriodicForwardFlow
open DistributionVortex DistributionAffine2D KillingRigidity RealSmoothSobolev
open DistributionRigidity DistributionAffine AdjointScalar LocalMoments
open GlobalVectorCalculus Periodization PhysicalStress
open LocalizedProjectedSpanning (Source value)
open GreenLogarithm (dot)
open PressureGrid ExteriorRigidity
open scoped Topology

local notation "P" => (ℝ × ℝ)
variable {ω : Set Torus} {a : ℝ} {O : Set P}

/-- Choose a lift of the observation point, a center for the test,
and a support scale with room to translate the test. -/
theorem place {O : Set P} (ho : IsOpen O) (hne : O.Nonempty) (x : P) :
    ∃ (n : Lattice) (c : P) (a : ℝ), 0 < a ∧ a < 1/10 ∧
      x + shift 1 n - c ∈ grid a ∧
      ∀ᶠ t in 𝓝 c, Metric.closedBall t a ⊆ O := by
  obtain ⟨c,hc⟩ := hne
  obtain ⟨ρ,hρ,hB⟩ := Metric.isOpen_iff.mp ho c hc
  let m := ⌊x.1 - c.1 + 1/2⌋
  let d := x.1 - c.1 - m
  have h₁ : -(1:ℝ)/2 ≤ d := by
    dsimp [d,m]
    linarith [Int.floor_le (x.1 - c.1 + 1/2)]
  have h₂ : d < 1/2 := by
    dsimp [d,m]
    linarith [Int.lt_floor_add_one (x.1 - c.1 + 1/2)]
  obtain ⟨δ,hδ,hr,hd,hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ρ ∧ d + δ < 1/2 ∧ d + δ ≠ 0 := by
    obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hρ (sub_pos.mpr h₂))
    obtain ⟨htρ,htd⟩ := lt_min_iff.mp ht'
    by_cases h : d+t = 0
    · exact ⟨t/2,by linarith,by linarith,by linarith,by linarith⟩
    exact ⟨t,ht,htρ,by linarith,h⟩
  let z : P := c - (δ,0)
  have hz : z ∈ O := by
    apply hB
    rw [Metric.mem_ball,dist_eq_norm]
    have h : z - c = -((δ,0) : P) := by dsimp [z]; ext <;> simp
    simpa [h,norm_neg,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hδ,max_eq_left hδ.le] using hr
  obtain ⟨r,hrr,hs⟩ := Metric.isOpen_iff.mp ho z hz
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min (show (0:ℝ) < 1/10 by norm_num)
    (lt_min (abs_pos.mpr hδ') (half_pos hrr)))
  obtain ⟨ha₁,h'⟩ := lt_min_iff.mp ha'
  obtain ⟨ha₂,ha₃⟩ := lt_min_iff.mp h'
  let n : Lattice := (-m,0)
  refine ⟨n,z,a,ha,ha₁,?_,?_⟩
  · have h : (x + shift 1 n - z).1 = d + δ := by
      simp [shift,n,d,z]
      ring
    rcases lt_abs.mp ha₂ with h'|h'
    · exact .inl (.inl (.inl ⟨⟨by rw [h]; linarith,by rw [h]; linarith⟩,trivial⟩))
    · exact .inl (.inr ⟨⟨by rw [h]; linarith,by rw [h]; linarith⟩,trivial⟩)
  · filter_upwards [Metric.ball_mem_nhds z (half_pos hrr)] with t ht
    intro y hy
    apply hs
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball] at ht ⊢
    linarith [dist_triangle y t z]

/-- The first-coordinate pressure source has curl −∂₂∂₁φ. -/
def field (φ : localTests O) : VectorTests O := (testDerivative O (1,0) φ,0)

theorem first (φ : localTests O) : integralFunctional O (field φ).1 = 0 := by
  rw [field,Prod.fst,DistributionAffine2D.integral_testDerivative_eq_zero]

theorem second (φ : localTests O) : integralFunctional O (field φ).2 = 0 := map_zero _

theorem curl_eq (φ : localTests O) : localCurl (field φ) = -mixed φ := by
  simp only [field,localCurl,map_zero,zero_sub,mixed]

abbrev testDisk (a : ℝ) : Set P := Metric.ball 0 a

theorem support_translate (t : P) (φ : localTests (testDisk a)) :
    tsupport (TranslatedInteractions.translate t (vectorField (field φ))) ⊆
      Metric.closedBall t a := by
  have h := tsupport_comp_subset_preimage (vectorField (field φ))
    (show Continuous (fun x : P => x - t) by fun_prop)
  intro x hx
  have hm : x-t ∈ testDisk a := vectorField_tsupport_subset (field φ) (h hx)
  rw [testDisk,Metric.mem_ball,dist_zero_right] at hm
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact hm.le

/-- A translated compact local probe as a genuine control generator. -/
def generator (t : P) (φ : localTests (testDisk a))
    (ht : Metric.closedBall t a ⊆ toTorus ⁻¹' ω) : Source ω where
  field := TranslatedInteractions.translate t (vectorField (field φ))
  smooth := TranslatedInteractions.translate_contDiff t (vectorField_contDiff _)
  compact := (isCompact_closedBall t a).of_isClosed_subset (isClosed_tsupport _)
    (support_translate t φ)
  support := (support_translate t φ).trans ht
  mean_first := (integral_sub_right_eq_self (μ := volume)
    (fun p => (vectorField (field φ) p).1) t).trans (first φ)
  mean_second := (integral_sub_right_eq_self (μ := volume)
    (fun p => (vectorField (field φ) p).2) t).trans (second φ)

abbrev response (φ : localTests (testDisk a)) : P → P :=
  (velocity (per (testDisk a) (mixed φ)) : P → P)

/-- Leray projection and periodization commute with these translations. -/
theorem translate_velocity (t : P) (φ : localTests (testDisk a))
    (ht : Metric.closedBall t a ⊆ toTorus ⁻¹' ω) (x : P) :
    LocalizedProjectedSpanning.velocity (generator t φ ht) x = -response φ (x-t) := by
  let s := generator t φ ht
  let Z : SmoothField := ⟨LocalizedProjectedSpanning.velocity s,
    LocalizedProjectedSpanning.velocity_contDiff s,LocalizedProjectedSpanning.velocity_periodic s⟩
  let F : SmoothField := ⟨LocalizedProjectedSpanning.input s,
    LocalizedProjectedSpanning.input_contDiff s,LocalizedProjectedSpanning.input_periodic s⟩
  have hF : PhysicalTranslation.translate t (vector (field φ)) = F := by
    apply Subtype.ext
    exact (TranslatedInteractions.periodizeVector_translate t 1 (vectorField (field φ))).symm
  suffices h : PhysicalTranslation.translate t (velocity (per (testDisk a) (-mixed φ))) = Z by
    rw [map_neg,map_neg] at h
    exact congrFun (congrArg Subtype.val h.symm) x
  apply realize_injective 0
  rw [← PhysicalTranslation.operator_realize,← curl_eq,
    velocity_of_curl 0 _ (first φ) (second φ),← vector_projection,
    PhysicalTranslation.operator_projection,PhysicalTranslation.operator_realize,hF]
  exact LocalizedProjectedSpanning.projection_input 0 s

/-- A single fixed family of translates detects every direction.
The admissible neighborhood can be shrunk arbitrarily. -/
theorem detects (ha : 0 < a) (hs : a < 1/10)
    (φ : localTests (testDisk a)) (hφ : 0 < integralFunctional (testDisk a) φ)
    (x c : P) (hp : x-c ∈ grid a)
    {V : Set P} (hV : V ∈ 𝓝 c) (e : P) (he : e ≠ 0) :
    ∃ t ∈ V, dot e (response φ (x-t)) ≠ 0 := by
  by_contra! hn
  have ht : Tendsto (fun p => x-p) (𝓝 (x-c)) (𝓝 c) := by
    simpa [ContinuousAt] using (show Continuous (fun p : P => x-p) by fun_prop).continuousAt (x := x-c)
  have hz : (pairing e ∘ response φ) =ᶠ[𝓝 (x-c)] (fun _ => 0) := by
    filter_upwards [ht hV] with p hp'
    have h := hn (x-p) hp'
    rw [sub_sub_cancel] at h
    exact h
  let f := per (testDisk a) (mixed φ)
  have hzero (p : P) (h : p ∈ grid a) : (f : P → ℝ) p = 0 := by
    change ∑ᶠ n : Lattice, (mixed φ : SchwartzMap P ℝ) (p + shift 1 n) = 0
    apply finsum_eq_zero_of_forall_eq_zero
    intro n
    by_contra hn'
    have hb : p + shift 1 n ∈ testDisk a := (mixed φ).property.2 (subset_tsupport _ hn')
    rw [testDisk,Metric.mem_ball,dist_zero_right] at hb
    exact (grid_off ha h n).not_ge hb.le
  have hmean : mean f = 0 := by
    rw [show f = per (testDisk a) (mixed φ) from rfl,per_mean]
    exact DistributionAffine2D.integral_testDerivative_eq_zero _ _
  have hcurl (p : P) (h : p ∈ grid a) : planarCurl (velocity f) p = 0 := by
    rw [← curl_apply,curl_velocity,hmean,hzero p h,sub_zero]
  obtain ⟨b,hb⟩ := ExteriorRigidity.constant (open_grid a) (connected_grid hs)
    (ScalarForcing.analytic_velocity f (open_grid a) hzero)
    (fun p _ => velocity_div f p) hcurl hp he hz
  exact ScalarForcing.mixed_velocity_nonconstant ha hs φ
    (φ.property.2.trans Metric.ball_subset_closedBall) hφ b
    (fun p h k => hb p (collar h k))

theorem span_values (ho : IsOpen ω) (hne : ω.Nonempty) (q : Torus) :
    Submodule.span ℝ (Set.range (fun s : Source ω => value s q)) = ⊤ := by
  obtain ⟨x,rfl⟩ := toTorus_surjective q
  have hlift : (toTorus ⁻¹' ω).Nonempty := by
    obtain ⟨q',hq'⟩ := hne
    obtain ⟨y,rfl⟩ := toTorus_surjective q'
    exact ⟨y,hq'⟩
  obtain ⟨n,c,a,ha,hs,hp,hV⟩ := place (ho.preimage toTorus_continuous) hlift x
  obtain ⟨φ,_,_,h1,_⟩ := ScalarForcing.radial_bump (O := testDisk a) 0 ha
    (show Metric.ball ((0:ℝ), (0:ℝ)) a ⊆ testDisk a from Subset.rfl)
  have hφ : 0 < integralFunctional (testDisk a) φ := by
    change 0 < ∫ p, (φ : SchwartzMap P ℝ) p
    rw [h1]
    norm_num
  apply PlanarDualSpanning.span_eq_top_of_directional_detection
  intro e he
  obtain ⟨t,ht,ht'⟩ := detects ha hs φ hφ (x + shift 1 n) c hp
    (V := {t | Metric.closedBall t a ⊆ toTorus ⁻¹' ω}) hV e he
  refine ⟨generator t φ ht,?_⟩
  rw [LocalizedProjectedSpanning.value_toTorus,
    ← LocalizedProjectedSpanning.velocity_periodic _ x n,translate_velocity]
  simpa only [dot,Prod.fst_neg,Prod.snd_neg,mul_neg,← neg_add,neg_ne_zero] using ht'

theorem visits (ho : IsOpen ω) (hne : ω.Nonempty) (V : Set Torus) (hV : IsOpen V)
    (hVn : V.Nonempty) :
    ∃ words : Finset (List (VisitingLoops.Letter (Source ω × ℝ))),
      ∀ q : Torus, ∃ w ∈ words,
        VisitingLoops.wordHomeomorph (FlowAccessibility.flowGenerators family) w q ∈ V := by
  apply VisitingLoops.exists_finite_visiting_words _ _ V hV hVn
  intro q
  exact FlowAccessibility.orbit_mem_nhds_of_spanning_flows (chart q) family family_zero
    family_continuous q (chart_mem_source q) (fun s => value s q)
    (fun s => family_coordinate_contDiffAt s q) (fun s => family_chart_hasDerivAt s q)
    (span_values ho hne q)

end ControlFoundations.HarmonicSpanning
