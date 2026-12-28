module

public import Planar.Linearised.WallCarrier
public import Planar.Linearised.WallReference
public import Planar.Linearised.Defect
public import Planar.Linearised.WallMomentum

/-! # Identification with the bounded-domain Euler return operator

Transport an arbitrary approximate response back to a fixed reference
time. Its difference from the exact integral solution satisfies a
differential inequality in L². The error estimate only uses the uniform
residual bound and the initial mismatch. It passes to the full response
graph, even when the prescribed velocity has only H¹ regularity.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Passage Planar.Interior.WallEvolution
open scoped ContDiff Topology
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
variable {Y : Motion Ω} {D : Data Ω}
local notation "I" => Time S
set_option maxHeartbeats 850000

namespace Operators
variable (A : Operators dom V S) (hv : ContDiff ℝ ∞ (Function.uncurry V))
  (h : Driven dom Y D S) (hy : ∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (V t))

def mismatch (s : I) (x : Scalar Ω) (P : Motion Ω) (r : ℝ) : Scalar Ω :=
  A.flow.transport.op s (A.flow.transport.clip r) (P.q r).1 -
  A.flow.transport.op s (A.flow.transport.clip r)
    (A.solution x 0 (s,A.flow.transport.clip r))

theorem mismatch_norm (s : I) (x : Scalar Ω) (P : Motion Ω) (t : I) :
    ‖A.mismatch s x P t‖ = dist (P.q t).1 (A.solution x 0 (s,t)) := by
  rw [mismatch,← map_sub,Kernel.clip_eq,A.flow.isometry,dist_eq_norm]

theorem mismatch_continuous (s : I) (x : Scalar Ω) (P : Motion Ω) :
    Continuous (A.mismatch s x P) := by
  have hc := continuous_const (y := s) |>.prodMk A.flow.transport.clip_continuous
  exact (A.flow.transport.strong.comp (hc.prodMk P.cont.fst)).sub
    (A.flow.transport.strong.comp (hc.prodMk ((A.solution x 0).continuous.comp hc)))

include hv h hy in
theorem mismatch_derivative (s : I) (x : Scalar Ω) (P : Motion Ω) (t : I)
    (hp : P.q t ∈ valid dom) :
    HasDerivWithinAt (A.mismatch s x P)
      (A.flow.transport.op s t (-defect 0 (Y.q t) (P.q t) (P.r t) -
        A.N.op t ((P.q t).1 - A.solution x 0 (s,t)))) (Icc 0 S) t := by
  have hd := (A.flow.transport.equation_A_17 A.N x 0 s).material_derivative A.flow.laws s t
  have he := (A.carrier_derivative hv hy P s t hp).sub hd
  rw [← map_sub] at he
  have eq : -defect 0 (Y.q t) (P.q t) (P.r t) -
        A.N.op t ((P.q t).1 - A.solution x 0 (s,t)) =
      P.r t + (P.q t).2.2.1 (Y.q t).1 - (0 - A.N.op t (A.solution x 0 (s,t))) := by
    rw [defect,zero_smul,linearized,map_sub,reference_correction A hv h hy t (P.q t).1]
    abel
  rw [eq]
  exact he

include hv h hy in
theorem approximate_bound (s T : I) (ht : (T:ℝ) = S) (x : Scalar Ω) :
    ∃ M : ℝ, ∀ ε : ℝ, 0 < ε → ∀ P : Motion Ω,
      Approx dom Y s S P ε → dist (P.q s).1 x ≤ ε →
      dist (P.q S).1 (A.solution x 0 (s,T)) ≤ M * ε := by
  obtain ⟨M,hM⟩ := defect_bound (E := Scalar Ω) s.property.2 A.N.nonneg
  refine ⟨M,fun ε hε P ha hi => ?_⟩
  have h0 : ‖A.mismatch s x P s‖ ≤ ε := by
    have he : A.solution x 0 (s,s) = x :=
      (A.flow.transport.equation_A_17 A.N x 0 s).initial A.flow.laws
    rw [mismatch_norm,he]
    exact hi
  have hc := hM ε hε (A.mismatch s x P) (A.mismatch_continuous s x P).continuousOn h0
  have hT := A.mismatch_norm s x P T
  rw [ht] at hT
  rw [← hT]
  apply hc
  intro r hr
  let t : I := ⟨r,s.property.1.trans hr.1,hr.2.le⟩
  obtain ⟨hp,hd⟩ := ha r ⟨hr.1,hr.2.le⟩
  refine ⟨_,(A.mismatch_derivative hv h hy s x P t hp).mono
    (Icc_subset_Icc s.property.1 le_rfl),?_⟩
  rw [A.flow.isometry]
  refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_neg]; exact hd.le) ?_)
  have ht' := A.mismatch_norm s x P t
  rw [dist_eq_norm] at ht'
  change _ ≤ A.N.bound * ‖A.mismatch s x P t‖
  rw [ht']
  exact ((A.N.op t).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (A.N.estimate t) (norm_nonneg _))

include hv h hy in
theorem response_identification (s T : I) (ht : (T:ℝ) = S) {v z : X Ω}
    (hz : Response dom Y s S v z) :
    z = velocity dom A.flow A.N T s v := by
  apply dom.curl_bijective.injective
  rw [curl_velocity]
  obtain ⟨M,hm⟩ := A.approximate_bound hv h hy s T ht (curl Ω v)
  have he (n : ℕ) : dist (curl Ω z) (A.solution (curl Ω v) 0 (s,T)) ≤
      radius n + M * radius n := by
    obtain ⟨P,hp,hi,hf⟩ := hz _ (radius_pos n)
    rw [dist_comm] at hf
    exact (dist_triangle _ (P.q S).1 _).trans
      (add_le_add hf (hm _ (radius_pos n) P hp hi))
  have hlim := ge_of_tendsto' (radius_limit.add (radius_limit.const_mul M)) he
  simpa only [mul_zero,add_zero,dist_le_zero,solution] using hlim

include hv h hy in
theorem evolution_identification (s T : I) (ht : (T:ℝ) = S) :
    evolution h.rich s.property = velocity dom A.flow A.N T s := by
  apply ContinuousLinearMap.ext
  intro v
  exact A.response_identification hv h hy s T ht (response h.rich s.property v)

end Operators

/-- A single physical two-time evolution realizes all the terminal
operators for a driven reference path, for every insertion time. -/
theorem driven_evolution (dom : Domain Ω Γ) (h : Driven dom Y D S) (hS : 0 ≤ S) :
    ∃ (V : ℝ → Plane → Plane) (A : Operators dom V S),
      ContDiff ℝ ∞ (Function.uncurry V) ∧
      (∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (V t)) ∧
      ∀ s : I, evolution h.rich s.property =
        velocity dom A.flow A.N (⟨S,right_mem_Icc.mpr hS⟩ : I) s := by
  obtain ⟨V,hv,hy,⟨A⟩⟩ := reference_exists dom h hS
  exact ⟨V,A,hv,hy,fun s => A.evolution_identification hv h hy s _ rfl⟩

end Planar.Linearised.Wall
