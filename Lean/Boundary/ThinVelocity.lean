module
public import Boundary.LayerGradient
public import Boundary.LayerApprox
public import Boundary.SmoothBackground
public import Boundary.Contact

/-!
# Inverse curl of a bounded vorticity in a thin layer

The smooth estimate is stable under strong convergence of the source in
the energy space. Doubling the width in the approximation costs only a
factor of two in the constant. No regularity of the edge of the layer is
required.
-/

@[expose] public section
namespace LocalizedBoundary
open Spatial Set MeasureTheory Filter
open scoped Topology ContDiff

theorem Domain.thin_velocity {Ω Γ : Set Plane} (dom : Domain Ω Γ) :
    ThinVelocity dom := by
  obtain ⟨C,hC,hgrad⟩ := dom.layer_gradient
  refine ⟨2*C,by positivity,?_⟩
  intro q B ε hq hB hε z hz hout
  obtain ⟨f,w,hw,hf⟩ := layer_approx dom hq hB hε z hz hout
  have hbound (n : ℕ) : ∀ᵐ x ∂volume.restrict Ω,
      ‖curlVelocity dom (w n) x‖ ≤ 2*C * (B*q+ε) := by
    obtain ⟨hs,he,hi,ho⟩ := hf n
    obtain ⟨u,hu,hwall,hl,hv⟩ := dom.smooth_stream hs he
    have H : ∀ x ∈ Ω, planarLap u x = f n x := hl
    have h := hgrad (2*q) B ε (by positivity) hB hε u hu hwall
      (fun x hx => by rw [H x hx]; exact hi x hx)
      (fun x hx => by rw [H x hx]; exact ho x hx)
    filter_upwards [hv,ae_restrict_mem dom.isOpen.measurableSet] with x h₁ hx
    change ‖val Ω (reconstruction dom.curl_bijective (w n)) x‖ ≤ _
    rw [h₁,Function.comp_apply,Arc.turn_norm]
    exact (h x hx).trans (by nlinarith [mul_nonneg hC hε])
  have ht := ((curlVelocity dom).continuous.tendsto z).comp hw
  obtain ⟨σ,_,ha⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [ha,ae_all_iff.mpr hbound] with x hx hb
  exact le_of_tendsto hx.norm (Eventually.of_forall fun n => hb (σ n))

end LocalizedBoundary
