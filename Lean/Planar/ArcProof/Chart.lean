module

public import Planar.ArcProof.Placement
public import Planar.ArcProof.Labels
public import Boundary.StreamExtrema

/-!
# A chart adapted to two arbitrary control arcs

The joining interval can leave the prescribed control region. We use the
whole boundary for the auxiliary chart and will remove the joining interval
from both trace integrals by the support properties of the densities.
-/

@[expose] public noncomputable section
namespace Planar.ArcControl
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable {Ω Γ : Set Plane}

namespace Arcs
variable (c : Arcs Ω Γ)

def inletPos (y : ℝ) := c.L * (y-1)
def outletPos (y : ℝ) := c.d + (c.e-c.d) * (y-3)

theorem inlet_mem {y : ℝ} (hy : y ∈ Icc (1:ℝ) 2) : c.inletPos y ∈ Icc 0 c.L := by
  unfold inletPos
  exact ⟨mul_nonneg c.pos.le (sub_nonneg.mpr hy.1),
    mul_le_of_le_one_right c.pos.le (by linarith [hy.2])⟩

theorem outlet_mem {y : ℝ} (hy : y ∈ Icc (3:ℝ) 4) : c.outletPos y ∈ Icc c.d c.e := by
  have h := (sub_pos.mpr c.length_pos).le
  unfold outletPos
  refine ⟨le_add_of_nonneg_right (mul_nonneg h (sub_nonneg.mpr hy.1)),?_⟩
  linarith [mul_le_of_le_one_right h (show y-3 ≤ 1 by linarith [hy.2])]

/-- Both arclength coordinates, and the inlet normal needed in the second
Green identity, agree with the original data exactly. -/
structure Aligned (d : Chart Ω (frontier Ω)) : Prop where
  embedded : d.Embedded
  oriented : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv d.ξ y) = d.rate y • turn (d.n y)
  inlet : ∀ y ∈ Icc (1:ℝ) 2, d.ξ y = c.ξ (c.inletPos y)
  outlet : ∀ y ∈ Icc (3:ℝ) 4, d.ξ y = c.ξ (c.outletPos y)
  normal : ∀ y ∈ Icc (1:ℝ) 2, d.n y = c.n (c.inletPos y)

set_option maxHeartbeats 1400000 in
theorem aligned_chart (dom : Domain Ω Γ) : ∃ d : Chart Ω (frontier Ω), c.Aligned d := by
  obtain ⟨w⟩ := WallMotion.exists_motion dom
  obtain ⟨γ,hγ,hwall⟩ := dom.wall_curve
  have hconn : IsPreconnected (frontier Ω) := hwall ▸ isPreconnected_range hγ.continuous
  let x := c.ξ 0
  have hx : x ∈ frontier Ω := c.frontier_mem dom (Or.inl (left_mem_Icc.mpr c.pos.le))
  obtain ⟨s,hs,he,hn⟩ := w.first_outlet c hconn
  have hM := sub_pos.mpr c.length_pos
  let u := s+(c.e-c.d)
  have hu : 0 < u := add_pos (c.pos.trans hs) hM
  obtain ⟨δ,hδ,hi⟩ := w.room hu hn
  obtain ⟨h,hh,h₀,h₅,hI,hO⟩ := Labels.parametrization c.pos hM hs hδ
  have hm := strictMono_of_deriv_pos hh.pos
  have hmap : MapsTo h (Icc 0 5) (Icc (-δ) (u+δ)) :=
    fun _ hy => ⟨h₀.le.trans (hm.monotone hy.1),(hm.monotone hy.2).trans h₅.le⟩
  have hrate (y : ℝ) (hy : y ∈ Icc (1:ℝ) 2) : deriv h y = c.L := by
    have hD : HasDerivAt c.inletPos c.L y := by
      exact (((hasDerivAt_id' y).sub_const 1).const_mul c.L).congr_deriv (mul_one _)
    have hE : HasDerivWithinAt h c.L (Icc 1 2) y :=
      hD.hasDerivWithinAt.congr (fun z hz => hI z hz) (hI y hy)
    have hU := uniqueDiffOn_Icc (show (1:ℝ) < 2 by norm_num) _ hy
    exact (((hh.smooth.differentiable (by simp) y).hasDerivAt.hasDerivWithinAt).derivWithin
      hU).symm.trans (hE.derivWithin hU)
  let ξ := w.path x ∘ h
  let n := gradient w.ψ ∘ ξ
  have hξ : ContDiff ℝ ∞ ξ := (w.path_smooth x).comp hh.smooth
  have hn' : ContDiff ℝ ∞ n := (smooth_gradient w.smooth).comp hξ
  have hw (y : ℝ) : ξ y ∈ frontier Ω := w.on_wall hx _
  have hinj : InjOn ξ (Icc 0 5) := hi.comp hm.injective.injOn hmap
  have hor (y : ℝ) : vector (deriv ξ y) = deriv h y • turn (n y) := by
    have hd := (w.curve x (h y)).scomp y (hh.smooth.differentiable (by simp) y).hasDerivAt
    rw [show deriv ξ y = _ from hd.deriv, Arc.vector_smul, w.vector_field (w.on_wall hx (h y))]
    rfl
  let d : Chart Ω (frontier Ω) :=
    { ξ := ξ
      L := c.L
      n := n
      L_pos := c.pos
      smooth := hξ.contDiffOn
      inj := hinj.mono Ioo_subset_Icc_self
      rate := deriv h
      rate_pos := hh.pos
      rate_smooth := (contDiff_infty_iff_deriv.mp hh.smooth).2
      rate_inlet := hrate
      speed := fun y _ => by
        rw [hor y,norm_smul_of_nonneg (hh.pos y).le,Arc.turn_norm]
        exact (congrArg (deriv h y * ·) (w.normal (hw y))).trans (mul_one _)
      image := fun y _ => hw y
      wall := Subset.rfl
      normal := fun y _ => by
        refine ⟨w.ψ,w.smooth,(w.wall _ (hw y)).1,
          norm_ne_zero_iff.mp ((w.normal (hw y)).trans_ne one_ne_zero),
          Eventually.of_forall w.region,?_⟩
        rw [w.normal (hw y),inv_one,one_smul]
        rfl
      normal_smooth := hn'.contDiffOn }
  have hinlet (y : ℝ) (hy : y ∈ Icc (1:ℝ) 2) : ξ y = c.ξ (c.inletPos y) := by
    rw [show ξ y = w.path x (h y) by rfl,hI y hy]
    exact w.inlet_curve c (c.inlet_mem hy)
  refine ⟨d,⟨⟨hξ.continuous.continuousOn,hinj,fun y _ => hw y,
    w.path x (-δ),w.on_wall hx _,?_⟩,fun y _ => hor y,hinlet,?_,?_⟩⟩
  · rintro ⟨y,hy,heq⟩
    have hbase : -δ ∈ Icc (-δ) (u+δ) := left_mem_Icc.mpr (by linarith)
    exact (h₀.trans_le (hm.monotone hy.1)).ne (hi hbase (hmap hy) heq.symm)
  · intro y hy
    change w.path x (h y) = _
    rw [hO y hy, show (c.e-c.d)*(y-3) = c.outletPos y - c.d by unfold outletPos; ring]
    exact w.outlet_curve c he (c.outlet_mem hy)
  · intro y hy
    change gradient w.ψ (ξ y) = _
    rw [hinlet y hy,w.prescribed_normal c (Or.inl (c.inlet_mem hy))]

end Arcs
end Planar.ArcControl
