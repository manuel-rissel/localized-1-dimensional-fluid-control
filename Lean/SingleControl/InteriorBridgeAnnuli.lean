module
public import SingleControl.InteriorBridgeRank

/-! # Annular stream functions and the saturated local correction formula -/

@[expose] public noncomputable section
namespace SingleControl.InteriorBridge.Scales
open Set Filter Metric MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial Planar.Interior Shifts TwoDisk
open scoped Topology ContDiff
local notation "euc" => Complex.equivRealProdCLM.symm
local notation "Field" => Plane → Plane

/-- A sequence as in the rank test. We use the slightly more general
steadiness assumption in the paragraph following the proof. -/
structure Annuli where
  r : ℕ → ℝ
  R : ℕ → ℝ
  ψ : ℕ → Plane → ℝ
  pos : ∀ n, 0 < r n
  lt : ∀ n, r n < R n
  small : Tendsto R atTop (𝓝 0)
  smooth : ∀ n, ContDiff ℝ ∞ (ψ n)
  nonzero : ∀ n, ψ n ≠ 0
  shell : ∀ n, ∀ x ∈ tsupport (ψ n), dist (euc x) 0 ∈ Ioo (r n) (R n)
  steady : ∀ n, Steady (Extension.field (ψ n))

namespace Annuli
variable (a : Annuli) {i j : ℕ} {p y z : Plane} {b : ℝ} {O : Set Plane}

def field (y : Plane) (n : ℕ) : Field := Extension.field (move (a.ψ n) y)

def restrict (g : ℕ → ℕ) (hg : StrictMono g) : Annuli :=
  ⟨a.r ∘ g,a.R ∘ g,a.ψ ∘ g,fun i => a.pos (g i),fun i => a.lt (g i),a.small.comp hg.tendsto_atTop,
    fun i => a.smooth (g i),fun i => a.nonzero (g i),fun i => a.shell (g i),fun i => a.steady (g i)⟩

theorem outer (i : ℕ) : 0 < a.R i := (a.pos i).trans (a.lt i)

theorem support (i : ℕ) (hb : a.R i ≤ b) : tsupport (a.ψ i) ⊆ disk 0 b := by
  intro x hx
  rw [mem_disk ((a.outer i).trans_le hb),map_zero]
  exact (a.shell i x hx).2.trans_le hb

theorem compact (i : ℕ) : HasCompactSupport (a.ψ i) := by
  apply compact_of_radius (a.outer i)
  intro x hx
  have he : Planar.Profile.sq (x-0) < a.R i ^ 2 := a.support i le_rfl hx
  simpa only [sub_zero] using he.le

theorem located {x : Plane} (hx : x ∈ tsupport (a.field y i)) :
    dist (euc x) (euc y) ∈ Ioo (a.r i) (a.R i) := by
  have h : x-y ∈ tsupport (a.ψ i) :=
    tsupport_comp_subset_preimage (a.ψ i) (continuous_id.sub continuous_const)
      (WallEvolution.field_support (move (a.ψ i) y) hx)
  simpa [dist_eq_norm,map_sub] using a.shell i _ h

theorem supported (y : Plane) (i : ℕ) : Supported (disk y (a.R i)) (a.field y i) := by
  have hf := move_smooth (a.smooth i) y
  have hc := move_compact (a.compact i) y
  exact ⟨Extension.field_smooth hf,
    hc.of_isClosed_subset (isClosed_tsupport _) (WallEvolution.field_support _),
    fun x hx => (mem_disk (a.outer i)).mpr (a.located hx).2,Extension.field_div hf⟩

theorem relocated (y : Plane) (i : ℕ) : Steady (a.field y i) := by
  have h := field_move (a.smooth i) 0 y
  simp only [neg_zero,show move (a.ψ i) 0 = a.ψ i by funext t; simp [move]] at h
  rw [field,h]
  exact (a.steady i).relocate _ _

theorem same (h : a.R j ≤ a.r i) (y : Plane) :
    Disjoint (tsupport (a.field y i)) (tsupport (a.field y j)) := by
  apply Set.disjoint_left.mpr
  intro x hx hx'
  exact (a.located hx).1.not_ge ((a.located hx').2.le.trans h)

theorem apart (h : dist (euc y) (euc z) + a.R j ≤ a.r i) :
    Disjoint (tsupport (a.field y i)) (tsupport (a.field z j)) := by
  apply Set.disjoint_left.mpr
  intro x hx hx'
  have h₁ := (a.located hx).1
  have h₂ := (a.located hx').2
  rw [dist_comm] at h
  linarith [dist_triangle (euc x) (euc z) (euc y)]

theorem fits (hO : IsOpen O) (hy : y ∈ O) : ∀ᶠ i in atTop, Supported O (a.field y i) := by
  have hop := hO.preimage Complex.equivRealProdCLM.continuous
  have hmem : euc y ∈ Complex.equivRealProdCLM ⁻¹' O := by simpa using hy
  obtain ⟨d,hd,hb⟩ := Metric.isOpen_iff.mp hop _ hmem
  filter_upwards [a.small.eventually (gt_mem_nhds hd)] with i hi
  apply (a.supported y i).mono
  intro t ht
  have hh : euc t ∈ ball (euc y) d :=
    ((mem_disk (a.outer i)).mp ht).trans hi
  simpa using hb hh

end Annuli

end SingleControl.InteriorBridge.Scales
