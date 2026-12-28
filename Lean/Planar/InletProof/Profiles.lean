module

public import Planar.ArcProof.Densities

/-! # Transporting arbitrary smooth two-arc data to the wall labels -/

@[expose] public noncomputable section
namespace Planar.InletProof
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open ArcControl
variable (c : Arcs Ω Γ)

def inletPart (q : ℝ → ℝ) := (Ioo 0 c.L).indicator q
def outletPart (q : ℝ → ℝ) := (Ioo c.d c.e).indicator q

def OnArcs (q : ℝ → ℝ) : Prop := ContDiff ℝ ∞ q ∧ ∀ t ∉ region c, q t = 0

def pull : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun q y := c.L * inletPart c q (c.inletPos y) +
    (c.e-c.d) * outletPart c q (c.outletPos y)
  map_add' u v := by
    ext y
    by_cases hi : c.inletPos y ∈ Ioo 0 c.L <;>
      by_cases ho : c.outletPos y ∈ Ioo c.d c.e <;>
      simp [inletPart,outletPart,hi,ho] <;> ring
  map_smul' a u := by
    ext y
    by_cases hi : c.inletPos y ∈ Ioo 0 c.L <;>
      by_cases ho : c.outletPos y ∈ Ioo c.d c.e <;>
      simp [inletPart,outletPart,hi,ho] <;> ring

variable {c} {q : ℝ → ℝ}

theorem OnArcs.parts (h : OnArcs c q) (z : ℝ) :
    inletPart c q z + outletPart c q z = q z := by
  by_cases hi : z ∈ Ioo 0 c.L
  · have ho : z ∉ Ioo c.d c.e := fun h => by linarith [hi.2,h.1,c.gap]
    simp [inletPart,outletPart,hi,ho]
  by_cases ho : z ∈ Ioo c.d c.e
  · simp [inletPart,outletPart,hi,ho]
  simp [inletPart,outletPart,hi,ho,h.2 z (by simp [ArcControl.region,hi,ho])]

theorem OnArcs.inlet_smooth (h : OnArcs c q) : ContDiff ℝ ∞ (inletPart c q) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z < c.d
  · refine h.1.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hz] with t ht
    have ho : t ∉ Ioo c.d c.e := fun h' => ht.not_ge h'.1.le
    simpa [outletPart,ho] using h.parts t
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (c.gap.trans_le (not_lt.mp hz))] with t ht
    exact indicator_of_notMem (fun h' : t ∈ Ioo 0 c.L => ht.not_ge h'.2.le) _

theorem OnArcs.outlet_smooth (h : OnArcs c q) : ContDiff ℝ ∞ (outletPart c q) := by
  have he : outletPart c q = q - inletPart c q := by
    ext t
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (h.parts t))
  rw [he]
  exact h.1.sub h.inlet_smooth

theorem OnArcs.pull_smooth (h : OnArcs c q) : ContDiff ℝ ∞ (pull c q) :=
  (contDiff_const.mul (h.inlet_smooth.comp c.inlet_smooth)).add
    (contDiff_const.mul (h.outlet_smooth.comp c.outlet_smooth))

theorem pull_inlet (c : Arcs Ω Γ) (q : ℝ → ℝ) {y : ℝ} (hy : y ∈ Ioo (1:ℝ) 2) :
    pull c q y = c.L * q (c.inletPos y) := by
  have ho : c.outletPos y ∉ Ioo c.d c.e := fun h => by linarith [hy.2,(c.outlet_iff.mp h).1]
  simp [pull,inletPart,outletPart,c.inlet_iff.mpr hy,ho]

theorem pull_outlet (c : Arcs Ω Γ) (q : ℝ → ℝ) {y : ℝ} (hy : y ∈ Ioo (3:ℝ) 4) :
    pull c q y = (c.e-c.d) * q (c.outletPos y) := by
  have hi : c.inletPos y ∉ Ioo 0 c.L := fun h => by linarith [hy.1,(c.inlet_iff.mp h).2]
  simp [pull,inletPart,outletPart,c.outlet_iff.mpr hy,hi]

theorem pull_off (c : Arcs Ω Γ) (q : ℝ → ℝ) {y : ℝ}
    (hy : y ∉ Ioo (1:ℝ) 2 ∪ Ioo (3:ℝ) 4) : pull c q y = 0 := by
  have hi := mt (c.inlet_iff (y := y)).mp (fun h => hy (Or.inl h))
  have ho := mt (c.outlet_iff (y := y)).mp (fun h => hy (Or.inr h))
  simp [pull,inletPart,outletPart,hi,ho]

theorem OnArcs.compact (h : OnArcs c q) : HasCompactSupport q := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (0:ℝ)) (b := c.e)) ?_
  intro t ht
  have hr : t ∈ region c := by_contra fun hn => ht (h.2 t hn)
  rcases hr with hx|hx <;> constructor <;> linarith [hx.1,hx.2,c.pos,c.gap,c.length_pos]

theorem pull_compact (c : Arcs Ω Γ) (q : ℝ → ℝ) : HasCompactSupport (pull c q) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (1:ℝ)) (b := 4)) ?_
  intro t ht
  have hr : t ∈ Ioo (1:ℝ) 2 ∪ Ioo (3:ℝ) 4 := by_contra fun hn => ht (pull_off c q hn)
  rcases hr with hx|hx <;> constructor <;> linarith [hx.1,hx.2]

end Planar.InletProof
