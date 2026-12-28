module
public import SingleControl.Theorems.ZeroTraceEndpoint
public import SingleControl.InjectField
public import Planar.GeneralPulse.GlobalTrace
public import Planar.WallData.Zero

/-! # A solenoidal test with exactly the specified smooth tangential trace

The product of an extension of the trace and a normalized defining
function is Dirichlet. Its rotated gradient is an admissible energy
test and its tangential velocity recovers the original scalar.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.ZeroTrace
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open SingleControl.Reset SingleControl.Wall
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ α : ℝ → ℝ} {T M : ℝ}
    {l : VelocityInterpolation Ω M} {g : Signals c T}
    {w : V Ω T} {U : ℝ → H Ω}

open Planar.WallData (read read_ae)

theorem stream_test (dom : Domain Ω Γ) {ψ : Plane → ℝ}
    (hs : ContDiff ℝ ∞ ψ) (hw : ∀ x ∈ frontier Ω, ψ x = 0) :
    ∃ z : X Ω, ⇑(val Ω z) =ᵐ[volume.restrict Ω] turn ∘ gradient ψ := by
  obtain ⟨j,hj,_⟩ := dom.smooth_jet (smooth_gradient hs)
  have hd := Planar.WallData.smooth_zero dom hs hw (read_ae dom hs.continuous) hj
  let z : X Ω := ⟨turnJet j.val,turnJet_mem j.property,hd.zeroTrace.tangent⟩
  refine ⟨z,?_⟩
  filter_upwards [hj,turnField_ae (j.val 0)] with x hx he
  exact he.trans (congrArg turn hx)

theorem normalized_wall (dom : Domain Ω Γ) (c : Arcs Ω Γ) {y : ℝ}
    (hy : y ∈ region c) :
    WallDepth.wallNormal dom (c.ξ y) = c.n y ∧ ‖c.n y‖ = 1 := by
  have hi := union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self hy
  obtain ⟨ρ,hρ,h₀,hn,he,hg⟩ := c.normal y hi
  refine ⟨(WallDepth.wallNormal_eq dom (c.frontier_mem dom hi) hρ h₀ hn he).trans hg.symm,?_⟩
  rw [hg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

theorem matching_test (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ) :
    ∃ z : X Ω, traceMap dom c (tangent Ω z) = (Cone.Inlet.trace_Lp hφ).toLp φ := by
  obtain ⟨ψ,hψ,_,hψ',_⟩ := Planar.GeneralPulse.trace_extension_compact dom hφ.smooth hφ.off
  obtain ⟨ρ,hρ,_,_,hw⟩ := dom.wall_function
  obtain ⟨z,hz⟩ := stream_test dom (hψ.mul hρ)
    (fun x hx => mul_eq_zero_of_right _ (hw x hx).1)
  refine ⟨z,Lp.ext ?_⟩
  filter_upwards [trace_normal dom c z (hψ.mul hρ) hz,
    (Cone.Inlet.trace_Lp hφ).coeFn_toLp,ae_restrict_mem (μ := (volume : Measure ℝ))
      (show MeasurableSet (region c) from measurableSet_Ioo.union measurableSet_Ioo)]
    with y he he' hy
  obtain ⟨hn,hu⟩ := normalized_wall dom c hy
  have hi := union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self hy
  obtain ⟨h₀,hg⟩ := hw _ (c.frontier_mem dom hi)
  rw [he,he',normalDerivative]
  change ⟪gradient (ψ*ρ) (c.ξ y),c.n y⟫_ℝ = φ y
  rw [Injection.gradient_mul hψ hρ,h₀,zero_smul,add_zero,hg,hn,
    real_inner_smul_left,real_inner_self_eq_norm_sq,hu,one_pow,mul_one,hψ' _ hy]

theorem trace_injective (hφ : Inlet.Trace c φ)
    (he : (Cone.Inlet.trace_Lp hφ).toLp φ = 0) : φ = 0 := by
  have ha : φ =ᵐ[volume.restrict (region c)] (fun _ => (0:ℝ)) := by
    have h := (Cone.Inlet.trace_Lp hφ).coeFn_toLp.symm
    rw [he] at h
    exact h.trans (Lp.coeFn_zero ℝ 2 (Cone.Inlet.ds c))
  have ho : IsOpen (region c) := isOpen_Ioo.union isOpen_Ioo
  have hi := Measure.eqOn_of_ae_eq ha hφ.smooth.continuous.continuousOn
    continuousOn_const (by rw [ho.interior_eq]; exact subset_closure)
  funext s
  by_cases hs : s ∈ Ioo 0 c.L
  · exact hi (Or.inl hs)
  exact hφ.off _ hs

end SingleControl.Theorems.ZeroTrace
