module
public import Boundary.TransportTest
public import Boundary.TestBounds
public import Boundary.ActiveCollar
public import Boundary.WallDerivatives

/-!
# The test for the switched transport

The extension is chosen separately for each terminal test. Its support
on the boundary is contained in the open inlet. The signed depth gives
one lower bound both there and in the adjacent fluid collar.
-/
@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Spatial Characteristics
open scoped ContDiff

variable {Ω Γ : Set Plane} {c : Chart Ω Γ}

theorem HarmonicLifts.pullbacks (w : HarmonicLifts c) (S : ℝ) : w.Pullbacks S := by
  obtain ⟨d⟩ := w.mean.dom.wall_depth c
  let hb := w.mean.dom.bounded.closure
  let X := (w.first.extend hb).Z
  let Y := ((w.first.second w.mean.meanStream).extend hb).Z
  have hx : ContDiff ℝ ∞ X := (w.first.extend hb).smooth
  have hy : ContDiff ℝ ∞ Y := ((w.first.second w.mean.meanStream).extend hb).smooth
  have hd := (d.smooth.fderiv_right (m := ∞) (by simp)).continuous
  have hw (y : ℝ) (h : y ∈ Ioc (1:ℝ) 2) : d.depth (c.ξ y) = 0 :=
    d.wall y ⟨lt_trans (by norm_num) h.1,h.2.trans_lt (by norm_num)⟩
  intro φ
  obtain ⟨p,hp,hpc,hs,he⟩ := w.mean.transport_test S φ
  obtain ⟨m,hm,ha,hc⟩ := active_collar w.mean.dom.isOpen hpc d.smooth.continuous d.region
    (hd.clm_apply hx.continuous) (hd.clm_apply hy.continuous) (w.depth_flux d) hs
  obtain ⟨L,u,hu⟩ := makeTest (S := S) hx hy hp hpc d.smooth d.compact
    (w.first.speed_ge w.mean.meanStream hb) hm d.region hw (w.depth_flux d) ha hc
  exact ⟨L,m,u,fun t ht r hr => (hu t _).trans (he t ht r hr)⟩

end LocalizedBoundary
