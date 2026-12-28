module

public import SingleControl.PulseJump
public import Boundary.SmoothBackground
public import Boundary.VelocityLady
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Identification with the physical curl inverse

We use the solenoidal Sobolev velocity, its L² value and the inverse
of curl on the bounded domain. Its negative Gram operator on scalar
data is the Dirichlet solution operator. We verify this identification
first for smooth scalar data.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {L δ ρ C : ℝ} {A E Ω Γ : Set Plane} {f : Frame L} {p ψ : Plane → ℝ}

def recover (dom : Domain Ω Γ) : Scalar Ω →L[ℝ] H Ω :=
  (val Ω).comp (reconstruction dom.curl_bijective).toContinuousLinearMap

def potentialMap (dom : Domain Ω Γ) : Scalar Ω →L[ℝ] Scalar Ω :=
  -((ContinuousLinearMap.adjoint (recover dom)).comp (recover dom))

theorem potential_pairing (dom : Domain Ω Γ) (z w : Scalar Ω) :
    ⟪potentialMap dom z,w⟫_ℝ = -⟪recover dom z,recover dom w⟫_ℝ := by
  simp only [potentialMap,neg_apply,ContinuousLinearMap.comp_apply,
    inner_neg_left,ContinuousLinearMap.adjoint_inner_left]

lemma value_pairing {u v : H Ω} {ψ φ : Plane → ℝ}
    (hu : ⇑u =ᵐ[volume.restrict Ω] turn ∘ Spatial.gradient ψ)
    (hv : ⇑v =ᵐ[volume.restrict Ω] turn ∘ Spatial.gradient φ) :
    ⟪u,v⟫_ℝ = ∫ x in Ω, gradPair ψ φ x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,hv] with x hx hy
  rw [hx,hy,PiLp.inner_apply,Fin.sum_univ_two]
  simp [gradPair,add_comm,mul_comm]

lemma velocity_norm (ψ : Plane → ℝ) (x : Plane) :
    ‖turn (Spatial.gradient ψ x)‖ ≤ ‖vectorEquiv.toContinuousLinearMap‖ * ‖velocity ψ x‖ := by
  have he : turn (Spatial.gradient ψ x) = vectorEquiv (velocity ψ x) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [vectorEquiv_apply,vector,velocity,rotate]
  rw [he]
  exact vectorEquiv.toContinuousLinearMap.le_opNorm _

def scalar (ha : IsCompact A) (hp : ContinuousOn p A) : Scalar (interior A) :=
  (interior_lp ha hp).toLp p

lemma scalar_ae (ha : IsCompact A) (hp : ContinuousOn p A) :
    ⇑(scalar ha hp) =ᵐ[volume.restrict (interior A)] p :=
  (interior_lp ha hp).coeFn_toLp

lemma scalar_norm (ha : IsCompact A) (hp : ContinuousOn p A) :
    ‖scalar ha hp‖ = size A p := by
  rw [size,← sqrt_sq (norm_nonneg _),Lp.norm_sq_eq_integral_sq]
  congr 1
  apply integral_congr_ae
  filter_upwards [scalar_ae ha hp] with x hx
  rw [hx]

namespace Tube
variable (T : Tube f A E δ)
include T

theorem wall_interior : frontier (interior A) = frontier A := by
  refine Subset.antisymm frontier_interior_subset ?_
  intro x hx
  refine ⟨?_,by rw [interior_interior]; exact hx.2⟩
  rw [T.wall] at hx
  obtain ⟨s,rfl⟩ := hx
  have ht : Tendsto (f.chart s) (𝓝[>] 0) (𝓝 (f.point s)) := by
    simpa using (f.dd s 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT T.depth] with d hd
  exact T.inner s d ⟨hd.1,by linarith [hd.1,hd.2]⟩

theorem stream_exists (dom : Domain (interior A) Γ) {z : Scalar (interior A)}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hz : ⇑z =ᵐ[volume.restrict (interior A)] p) :
    ∃ ψ : Plane → ℝ, Stream A p ψ ∧
      ⇑(recover dom z) =ᵐ[volume.restrict (interior A)] turn ∘ Spatial.gradient ψ := by
  obtain ⟨ψ,hreg,hw,he,hu⟩ := dom.smooth_stream hp hz
  rw [T.wall_interior] at hw
  exact ⟨ψ,⟨hreg.of_le (by simp),hw,he⟩,hu⟩

theorem potential_identify (dom : Domain (interior A) Γ) {z : Scalar (interior A)}
    (hs : Stream A p ψ)
    (hu : ⇑(recover dom z) =ᵐ[volume.restrict (interior A)] turn ∘ Spatial.gradient ψ) :
    potentialMap dom z = scalar T.compact hs.regular.continuous.continuousOn := by
  let w := scalar T.compact hs.regular.continuous.continuousOn
  apply ext_inner_right ℝ
  intro v
  refine (testSpace_dense dom.isOpen).induction_on
    (p := fun v => ⟪potentialMap dom z,v⟫_ℝ = ⟪w,v⟫_ℝ) v
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
  intro a
  have ha := representative_represents a
  obtain ⟨φ,hφ,hv⟩ := T.stream_exists dom ha.1 ha.2.2.2.symm
  change ⟪potentialMap dom z,a.val⟫_ℝ = ⟪w,a.val⟫_ℝ
  rw [potential_pairing,value_pairing hu hv,green T.compact hs.regular hφ.regular hs.zero,
    neg_neg,L2.inner_def]
  apply integral_congr_ae
  have hw : ⇑w =ᵐ[volume.restrict (interior A)] ψ :=
    scalar_ae T.compact hs.regular.continuous.continuousOn
  filter_upwards [hw,ha.2.2.2,ae_restrict_mem dom.isOpen.measurableSet] with x hx hy hz
  rw [hx,hφ.source x hz,hy,Real.inner_apply,mul_comm]

end Tube
end SingleControl.Pulse.Cartesian
