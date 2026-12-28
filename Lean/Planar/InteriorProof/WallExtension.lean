module

public import Planar.InteriorProof.WallBound
public import Planar.InteriorProof.Admissible

/-!
# The linear trace theorem on a bounded domain

First extend the classical angular derivative from smooth loads using
the trace bound and density. Multiplication by the torsion function
and the continuation argument give the density before imposing the
four moment constraints.
-/

@[expose] public noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ D : Set Plane}

namespace SmoothTrace

def loads (Ω : Set Plane) : Submodule ℝ (Scalar Ω) where
  carrier := {z | ∃ f : Plane → ℝ, ContDiff ℝ ∞ f ∧ ⇑z =ᵐ[volume.restrict Ω] f}
  zero_mem' := ⟨0,contDiff_const,Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro a b ⟨f,hf,ha⟩ ⟨g,hg,hb⟩
    exact ⟨_,hf.add hg,(Lp.coeFn_add _ _).trans (ha.add hb)⟩
  smul_mem' := by
    rintro a b ⟨f,hf,hb⟩
    refine ⟨_,hf.const_smul a,(Lp.coeFn_smul a b).trans ?_⟩
    filter_upwards [hb] with x hx
    exact congrArg (a • ·) hx

theorem dense (ho : IsOpen Ω) : DenseRange (loads Ω).subtypeL := by
  apply (testSpace_dense ho).mono
  rintro _ ⟨z,rfl⟩
  obtain ⟨f,hf⟩ := z.property
  exact ⟨⟨z.val,f,hf.1,hf.2.2.2.symm⟩,rfl⟩

variable (dom : Domain Ω Γ)

def RepresentsVelocity (z : Scalar Ω) (v : Plane → ℝ) : Prop :=
  ContDiff ℝ ∞ v ∧ (∀ x ∈ frontier Ω, v x = 0) ∧
    ⇑(val Ω (reconstruction dom.curl_bijective z)) =ᵐ[volume.restrict Ω]
      turn ∘ Spatial.gradient v

theorem exists_stream (z : loads Ω) : ∃ v, RepresentsVelocity dom z.val v := by
  obtain ⟨f,hf,hz⟩ := z.property
  obtain ⟨v,hv,hw,_,he⟩ := dom.smooth_stream hf hz
  exact ⟨v,hv,hw,he⟩

def stream (z : loads Ω) := (exists_stream dom z).choose

theorem stream_spec (z : loads Ω) : RepresentsVelocity dom z.val (stream dom z) :=
  (exists_stream dom z).choose_spec

def V (z : loads Ω) : Plane → Vec := turn ∘ Spatial.gradient (stream dom z)

theorem smooth (z : loads Ω) : ContDiff ℝ ∞ (V dom z) :=
  turn.contDiff.comp (smooth_gradient (stream_spec dom z).1)

theorem V_eq (z : loads Ω) : ⇑(val Ω (reconstruction dom.curl_bijective z.val))
    =ᵐ[volume.restrict Ω] V dom z := (stream_spec dom z).2.2

theorem match_velocity (z : loads Ω) {W : Plane → Vec} (hW : Continuous W)
    (he : ⇑(val Ω (reconstruction dom.curl_bijective z.val)) =ᵐ[volume.restrict Ω] W) :
    EqOn (V dom z) W (closure Ω) := by
  have hv := (smooth dom z).continuous
  exact (Measure.eqOn_open_of_ae_eq ((V_eq dom z).symm.trans he) dom.isOpen
    hv.continuousOn hW.continuousOn).closure hv hW

theorem V_add (z w : loads Ω) : EqOn (V dom (z+w)) (V dom z + V dom w) (closure Ω) := by
  apply match_velocity dom _ ((smooth dom z).continuous.add (smooth dom w).continuous)
  rw [Submodule.coe_add,map_add,map_add]
  exact (Lp.coeFn_add _ _).trans ((V_eq dom z).add (V_eq dom w))

theorem V_smul (a : ℝ) (z : loads Ω) : EqOn (V dom (a • z)) (a • V dom z) (closure Ω) := by
  apply match_velocity dom _ ((smooth dom z).continuous.const_smul a)
  rw [Submodule.coe_smul_of_tower,map_smul,map_smul]
  refine (Lp.coeFn_smul a _).trans ?_
  filter_upwards [V_eq dom z] with x hx
  exact congrArg (a • ·) hx

theorem field_eq (v : Plane → ℝ) (x : Plane) :
    Extension.field v x = vectorEquiv.symm (turn (Spatial.gradient v x)) := by
  simp [Extension.field,vectorEquiv_symm_apply]

variable (G : WallGeometry Ω)

theorem mem (z : loads Ω) :
    MemLp (G.normalDerivative (stream dom z)) 2 angularMeasure :=
  (G.normal_continuous (stream_spec dom z).1).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def T : loads Ω →ₗ[ℝ] WallL2 where
  toFun z := (mem dom G z).toLp _
  map_add' z w := by
    apply Lp.ext
    refine (mem dom G (z+w)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    refine EventuallyEq.trans ?_ ((mem dom G z).coeFn_toLp.add (mem dom G w).coeFn_toLp).symm
    filter_upwards with t
    have he := V_add dom z w (G.onWall t.val).1
    simp only [V,Function.comp_apply,Pi.add_apply] at he
    simp only [WallGeometry.normalDerivative,field_eq,he,map_add,Pi.add_apply,add_div]
  map_smul' a z := by
    apply Lp.ext
    refine (mem dom G (a • z)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul a _).symm
    filter_upwards [(mem dom G z).coeFn_toLp] with t ht
    rw [Pi.smul_apply,ht]
    have he := V_smul dom a z (G.onWall t.val).1
    simp only [V,Function.comp_apply,Pi.smul_apply] at he
    simp only [WallGeometry.normalDerivative,field_eq,he,map_smul,smul_eq_mul,mul_div_assoc]

theorem T_bound (hf : WallFlux Ω G.γ) :
    ∃ C : ℝ, ∀ z : loads Ω, ‖T dom G z‖ ≤ C * ‖z‖ := by
  obtain ⟨M,hM,h⟩ := G.trace_bound dom hf
  let R := (reconstruction dom.curl_bijective).toContinuousLinearMap
  refine ⟨Real.sqrt M * ‖R‖, fun z => ?_⟩
  let j : H1 Ω := ⟨(R z.val).val,(R z.val).property.1⟩
  obtain ⟨A,hj,hV⟩ := dom.background_of_value (j := j) (smooth dom z) (V_eq dom z)
  have he : ‖T dom G z‖^2 = ∫ t : WallParameter, ‖A.V (G.γ t.val)‖^2 ∂angularMeasure := by
    rw [Lp.norm_sq_eq_integral_sq,hV]
    apply integral_congr_ae
    filter_upwards [(mem dom G z).coeFn_toLp] with t ht
    exact (congrArg (· ^ 2) ht).trans
      (G.normal_sq (stream_spec dom z).1 (stream_spec dom z).2.1 t)
  have hle := he.le.trans (h A)
  rw [hj] at hle
  rw [mul_assoc]
  apply le_trans (b := Real.sqrt M * ‖R z.val‖)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hM]
    exact hle
  exact mul_le_mul_of_nonneg_left (R.le_opNorm z.val) (Real.sqrt_nonneg M)

include dom in
theorem extension_exists (hf : WallFlux Ω G.γ) :
    ∃ K, WallTraceExtension G K := by
  obtain ⟨C,hC⟩ := T_bound dom G hf
  let U := (T dom G).mkContinuous C hC
  refine ⟨U.extend (loads Ω).subtypeL, ?_⟩
  intro z v hv hw hz
  let w : loads Ω := ⟨z,planarLap v,planarLap_smooth hv,hz⟩
  have he := match_velocity dom w (turn.continuous.comp (smooth_gradient hv).continuous)
    (laplace_reconstruction dom hv hw hz)
  have hext : U.extend (loads Ω).subtypeL z = U w :=
    U.extend_eq (dense dom.isOpen) isUniformEmbedding_subtype_val.isUniformInducing w
  rw [hext]
  refine (mem dom G w).coeFn_toLp.trans ?_
  filter_upwards with t
  have h := he (G.onWall t.val).1
  simp only [V,Function.comp_apply] at h
  simp only [WallGeometry.normalDerivative,field_eq,h]

end SmoothTrace

theorem Tests.traceRich (dom : Domain Ω Γ) (hD : IsOpen D) (hne : D.Nonempty)
    (hsub : D ⊆ Ω) {G : WallGeometry Ω} (hc : AngularParametrized Ω G.γ) :
    Tests.TraceRich dom D G := by
  obtain ⟨K,hK⟩ := SmoothTrace.extension_exists dom G hc.flux
  obtain ⟨N,hN,hle⟩ := hK.trace_codimension dom hD hne hsub (hK.dense dom hc)
  let M := (Tests.τ (dom := dom) (D := D) G).range.topologicalClosure
  let Q := N.liftQ M.mkQ (by rw [Submodule.ker_mkQ]; exact hle)
  apply FiniteDimensional.of_surjective Q
  intro x
  obtain ⟨y,rfl⟩ := M.mkQ_surjective x
  exact ⟨N.mkQ y,rfl⟩

end Planar.Interior
