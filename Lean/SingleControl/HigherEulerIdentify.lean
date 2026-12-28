module
public import SingleControl.HigherEulerPath
public import Planar.Linearised.WallResponse

/-! Identify arbitrary subintervals of a smooth path with the response graph.
No restriction on the force driving the path is needed. -/

@[expose] public noncomputable section
namespace SingleControl.HigherEuler
open Set Filter MeasureTheory Planar.Linearised Planar.Linearised.Wall
open LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open scoped Topology Interval ContDiff InnerProductSpace
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
variable (A : Operators dom V S) (hv : ContDiff ℝ ∞ (Function.uncurry V))
local notation "I" => Time S
open Planar.Interior Planar.Interior.Passage
variable {Y P : Motion Ω} {s t b : Time S} {x : Scalar Ω}
  {g : ℝ → Scalar Ω} {w : Time S → Scalar Ω}
  (hy : ∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (V t))

open Planar Planar.Interior.WallEvolution WallFlow SmoothFlow

open FlowAnalysis.GlobalVectorCalculus (planarCurl)
variable (h : Energy.Path dom Y S)

private theorem packed_hodge {q : TestSpace Ω} {v : Plane → Plane}
    (hv : ContDiff ℝ ∞ v) (he : Velocity dom (pack dom q) v) :
    (∀ x ∈ Ω, FlowAnalysis.PhysicalStress.divergence v x = 0) ∧
      EqOn (planarCurl v) (representative Ω q) Ω := by
  have hq := representative_represents q
  apply hodge dom q.val (representative Ω q) hq.1.continuous hq.2.2.2.symm v hv
  filter_upwards [he] with x hx
  change vectorEquiv.symm (curlVelocity dom q.val x) = v x at hx
  rw [← hx,vectorEquiv_symm_apply]
  ext i
  fin_cases i <;> simp

include hv hy h in
theorem correction (t : Time S) (w : Scalar Ω) :
    A.N.op t w = (Y.q t).2.2.1 w := by
  obtain ⟨q,hq⟩ := h.admissible t t.property
  have he := hy t t.property
  rw [← hq] at he ⊢
  have hc := (packed_hodge (q := q) (smooth_slice hv t) he).2
  apply Lp.ext
  refine (A.formula t w).trans (EventuallyEq.trans ?_ (coupling_ae dom q w).symm)
  filter_upwards [ae_restrict_mem dom.isOpen.measurableSet] with x hx
  have hd : planarCurl (V t) =ᶠ[𝓝 x] representative Ω q :=
    eventuallyEq_of_mem (dom.isOpen.mem_nhds hx) hc
  rw [grad_dot,hd.fderiv_eq]
  rfl


include hv h hy in
theorem derivative (s : I) (x : Scalar Ω) (P : Motion Ω) (t : I)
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
    rw [defect,zero_smul,linearized,map_sub,correction A hv hy h t (P.q t).1]
    abel
  rw [eq]
  exact he

include hv h hy in
theorem approximate_bound (s T : I) (ht : s ≤ T) (x : Scalar Ω) :
    ∃ M : ℝ, ∀ ε : ℝ, 0 < ε → ∀ P : Motion Ω,
      Approx dom Y s T P ε → dist (P.q s).1 x ≤ ε →
      dist (P.q T).1 (A.solution x 0 (s,T)) ≤ M * ε := by
  obtain ⟨M,hM⟩ := defect_bound (E := Scalar Ω) (show (s:ℝ) ≤ T from ht) A.N.nonneg
  refine ⟨M,fun ε hε P ha hi => ?_⟩
  have h0 : ‖A.mismatch s x P s‖ ≤ ε := by
    have he : A.solution x 0 (s,s) = x :=
      (A.flow.transport.equation_A_17 A.N x 0 s).initial A.flow.laws
    rw [Operators.mismatch_norm,he]
    exact hi
  have hc := hM ε hε (A.mismatch s x P) (A.mismatch_continuous s x P).continuousOn h0
  have hT := A.mismatch_norm s x P T
  rw [← hT]
  apply hc
  intro r hr
  let t : I := ⟨r,s.property.1.trans hr.1,hr.2.le.trans T.property.2⟩
  obtain ⟨hp,hd⟩ := ha r ⟨hr.1,hr.2.le⟩
  refine ⟨_,(derivative A hv hy h s x P t hp).mono
    (Icc_subset_Icc s.property.1 T.property.2),?_⟩
  rw [A.flow.isometry]
  refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_neg]; exact hd.le) ?_)
  have ht' := A.mismatch_norm s x P t
  rw [dist_eq_norm] at ht'
  change _ ≤ A.N.bound * ‖A.mismatch s x P t‖
  rw [ht']
  exact ((A.N.op t).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (A.N.estimate t) (norm_nonneg _))

include hv h hy in
theorem response_identification (s T : I) (ht : s ≤ T) {v z : X Ω}
    (hz : Response dom Y s T v z) :
    z = velocity dom A.flow A.N T s v := by
  apply dom.curl_bijective.injective
  rw [curl_velocity]
  obtain ⟨M,hm⟩ := approximate_bound A hv hy h s T ht (curl Ω v)
  have he (n : ℕ) : dist (curl Ω z) (A.solution (curl Ω v) 0 (s,T)) ≤
      radius n + M * radius n := by
    obtain ⟨P,hp,hi,hf⟩ := hz _ (radius_pos n)
    rw [dist_comm] at hf
    exact (dist_triangle _ (P.q T).1 _).trans
      (add_le_add hf (hm _ (radius_pos n) P hp hi))
  have hlim := ge_of_tendsto' (radius_limit.add (radius_limit.const_mul M)) he
  simpa only [mul_zero,add_zero,dist_le_zero,Operators.solution] using hlim


end SingleControl.HigherEuler
