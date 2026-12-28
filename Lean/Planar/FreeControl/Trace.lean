module

public import Planar.FreeControl.Limits
public import Boundary.GradientLimit
public import Boundary.TangentJet
public import Boundary.Contact

/-! # Representing the time derivative of a lift as a flux -/

@[expose] public noncomputable section
namespace Planar.FreeControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 280000

variable {dom : Domain Ω Γ} {ν T Δ s b t d : ℝ} {F G : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
local notation "μΩ" => volume.restrict Ω
variable {z y : ℝ → Scalar Ω} {W V A B : ℝ → H Ω} {f a : ℝ → ℝ}
  {z₀ y₀ : Scalar Ω} {M R K C : ℝ}
variable {L P : ℝ → Scalar Ω →L[ℝ] H Ω}

/-- A right inverse to the operation of testing a flux against
gradients. It represents a scalar source without taking derivatives
of the source. -/
def sourceMap (dom : Domain Ω Γ) : Scalar Ω →L[ℝ] H Ω :=
  (primitive_operator dom).choose.adjoint

theorem source_pair (dom : Domain Ω Γ) (q : TestSpace Ω) (z : Scalar Ω) :
    ⟪testGrad Ω q, sourceMap dom z⟫_ℝ = ⟪q.val,z⟫_ℝ := by
  obtain ⟨_,hp,_⟩ := (primitive_operator dom).choose_spec
  have hg : DirichletGraph q.val (testGrad Ω q) :=
    ⟨fun _ => q,tendsto_const_nhds,tendsto_const_nhds⟩
  rw [sourceMap,ContinuousLinearMap.adjoint_inner_right,hp hg]

theorem source_graph (dom : Domain Ω Γ) {v : Scalar Ω} {g : H Ω}
    (h : DirichletGraph v g) (z : Scalar Ω) :
    ⟪g, sourceMap dom z⟫_ℝ = ⟪v,z⟫_ℝ := by
  obtain ⟨_,hp,_⟩ := (primitive_operator dom).choose_spec
  rw [sourceMap,ContinuousLinearMap.adjoint_inner_right,hp h]

theorem lift_derivative (dom : Domain Ω Γ) (hy : ContinuousOn y (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt z (y t) t) :
    WeakFlux T z (fun t => sourceMap dom (y t)) := by
  intro q t ht
  have hy' : ContinuousOn y (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    exact hy.mono (Icc_subset_Icc_right ht.2)
  have hi : IntervalIntegrable y volume 0 t := hy'.intervalIntegrable
  have he : (∫ r in (0:ℝ)..t, y r) = z t - z 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hi
    rw [uIcc_of_le ht.1]
    exact fun r hr => hd r (Icc_subset_Icc_right ht.2 hr)
  rw [(sourceMap dom).intervalIntegral_comp_comm hi,he,source_pair]

theorem flux_add (hz : WeakFlux T z A) (hy : WeakFlux T y B)
    (ha : MemLp A 2 τ) (hb : MemLp B 2 τ) : WeakFlux T (z+y) (A+B) := by
  have he := hz.sub (hy.smul (-1)) ha (hb.const_smul (-1:ℝ))
  simpa only [neg_one_smul,sub_neg_eq_add] using he

theorem continuous_mem {E : Type*} [NormedAddCommGroup E] {u : ℝ → E}
    (h : ContinuousOn u (Icc 0 T)) : MemLp u 2 τ :=
  (memLp_two_iff_integrable_sq_norm (h.aestronglyMeasurable measurableSet_Icc)).mpr
    ((h.norm.pow 2).integrableOn_compact isCompact_Icc)

/-- Scalar boundary value, its spatial gradient and a flux for the
time derivative of a chosen smooth extension. -/
structure Trace (Ω : Set Plane) where
  g : ℝ → Scalar Ω
  grad : ℝ → H Ω
  dt : ℝ → H Ω

structure Trace.Valid (b : Trace Ω) (T : ℝ) : Prop where
  value : ContinuousOn b.g (Icc 0 T)
  gradient : ContinuousOn b.grad (Icc 0 T)
  time : ContinuousOn b.dt (Icc 0 T)
  derivative : WeakFlux T b.g b.dt

/-- Data in the reduction of (A.6). U is the potential velocity, D
multiplies by U+Kg and M multiplies vectors by the scalar g. -/
structure Fields (Ω : Set Plane) extends Trace Ω where
  U : ℝ → H1 Ω
  D : ℝ → Scalar Ω →L[ℝ] H Ω
  M : ℝ → H Ω →L[ℝ] H Ω

namespace Fields
variable {b : Fields Ω}
def velocity (b : Fields Ω) (dom : Domain Ω Γ) (z : ℝ → Scalar Ω) (t : ℝ) :=
  b.U t + dom.tangent (z t)

def operator (b : Fields Ω) (dom : Domain Ω Γ) (t : ℝ) :=
  b.D t + (b.M t).comp (curlVelocity dom)

def offset (b : Fields Ω) (ν : ℝ) (t : ℝ) :=
  b.D t (b.g t) - ν • b.grad t - b.dt t

def load (b : Fields Ω) (ν : ℝ) (F : ℝ → H Ω) (t : ℝ) :=
  turnField Ω (F t) + b.offset ν t

structure Valid (dom : Domain Ω Γ) (b : Fields Ω) (T : ℝ) : Prop extends b.toTrace.Valid T where
  potential : ContinuousOn b.U (Icc 0 T)
  drift : ContinuousOn b.D (Icc 0 T)
  mult : ContinuousOn b.M (Icc 0 T)
  drift_ae : ∀ t ∈ Icc 0 T, ∀ v : Scalar Ω, ∀ᵐ x ∂volume.restrict Ω,
    b.D t v x = v x • (b.velocity dom b.g t).val 0 x
  mult_ae : ∀ t ∈ Icc 0 T, ∀ v : H Ω, ∀ᵐ x ∂volume.restrict Ω, b.M t v x = b.g t x • v x

theorem Valid.op (h : Valid dom b T) : ContinuousOn (b.operator dom) (Icc 0 T) :=
  h.drift.add (h.mult.clm_comp continuousOn_const)

theorem Valid.shift (h : Valid dom b T) (ν : ℝ) : ContinuousOn (b.offset ν) (Icc 0 T) :=
  ((h.drift.clm_apply h.value).sub (h.gradient.const_smul ν)).sub h.time

theorem Valid.load_mem (h : Valid dom b T) (ν : ℝ) (hf : MemLp F 2 τ) :
    MemLp (b.load ν F) 2 τ :=
  ((turnField Ω).comp_memLp' hf).add (continuous_mem (h.shift ν))

end Fields

end Planar.FreeControl
