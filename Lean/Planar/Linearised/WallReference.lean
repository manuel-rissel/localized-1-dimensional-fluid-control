module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.WallEvolution.Rule
public import Planar.Linearised.WallHodge
public import Planar.Linearised.Physical

/-! # The linearisation along a bounded-domain Euler return

For a driven trajectory the velocity reconstructed from its test
vorticity agrees with the given smooth representative. The classical
curl identity on the open fluid region also identifies the spatial
derivative appearing in the nonlocal term.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior.Passage
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
open scoped ContDiff Topology
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {S : ℝ} {V : ℝ → Plane → Plane}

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

theorem reference_correction (A : Operators dom V S)
    (hv : ContDiff ℝ ∞ (Function.uncurry V))
    {Y : Motion Ω} {D : Data Ω} (h : Planar.Interior.WallEvolution.Driven dom Y D S)
    (hy : ∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (V t)) (t : Time S) (w : Scalar Ω) :
    A.N.op t w = (Y.q t).2.2.1 w := by
  obtain ⟨q,hq⟩ := (h.euler t t.property).1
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

theorem reference_exists (dom : Domain Ω Γ) {Y : Motion Ω} {D : Data Ω}
    (h : Planar.Interior.WallEvolution.Driven dom Y D S) (hS : 0 ≤ S) :
    ∃ V : ℝ → Plane → Plane, ContDiff ℝ ∞ (Function.uncurry V) ∧
      (∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (V t)) ∧ Nonempty (Operators dom V S) := by
  obtain ⟨V,hv,hy⟩ := h.smooth
  refine ⟨V,hv,hy,moving_operators dom hS hv
    (Planar.Interior.WallEvolution.tangent h.euler hv hy) ?_⟩
  intro t ht
  obtain ⟨q,hq⟩ := (h.euler t ht).1
  have he := hy t ht
  rw [← hq] at he
  exact (packed_hodge (q := q) (smooth_slice hv t) he).1

end Planar.Linearised.Wall
