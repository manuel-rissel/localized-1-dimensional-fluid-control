module
public import SingleControl.SignedPassiveRegular
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Half-open level cells and their retained indices -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate
open scoped Topology ContDiff
set_option maxHeartbeats 950000

variable {L h u τ l Q s θ t v r M R d T O gain : ℝ} {K K₀ U I : Set ℝ}
    {k n : ℤ} {b φ χ ψ : ℝ → ℝ} {f : Frame L}
    {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}
    {dom : Domain Ω Γ} {F : Finset (Probe I)} {i j : Inlet.Fibre p t}
    {e : Persistent dom B F U} {q : Window B U u} {a : Aligned f c θ}
    {prep : Calibration.Preparation b}


def meshLevel (h : ℝ) (k : ℤ) := (k:ℝ)*(2*Real.pi)*h
def meshCell (h : ℝ) (k : ℤ) := Ico (meshLevel h k - Real.pi*h) (meshLevel h k + Real.pi*h)
def nearestLevel (h v : ℝ) := ⌊(v+Real.pi*h)/(2*Real.pi*h)⌋

theorem cell_iff (hh : 0 < h) : v ∈ meshCell h k ↔ nearestLevel h v = k := by
  have hp : 0 < 2*Real.pi*h := by positivity
  rw [meshCell,mem_Ico,nearestLevel,Int.floor_eq_iff,le_div_iff₀ hp,div_lt_iff₀ hp]
  unfold meshLevel
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem level_center (hh : 0 < h) (k : ℤ) : meshLevel h k ∈ meshCell h k :=
  ⟨sub_le_self _ (by positivity),lt_add_of_pos_right _ (by positivity)⟩

theorem cell_radius (hv : v ∈ meshCell h k) : |v - meshLevel h k| ≤ Real.pi*h :=
  abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩

theorem near_cell (hh : 0 < h) (ht : τ < Real.pi) (hv : |v-meshLevel h k| ≤ τ*h) :
    v ∈ meshCell h k := by
  have he := abs_lt.mp (hv.trans_lt (mul_lt_mul_of_pos_right ht hh))
  exact ⟨by linarith [he.1],by linarith [he.2]⟩

structure LevelGrid (K₀ K : Set ℝ) (h : ℝ) where
  cells : Finset ℤ
  pos : 0 < h
  small : h ≤ 1
  keep : ∀ k ∈ cells, meshCell h k ⊆ K
  covers : ∀ v ∈ K₀, nearestLevel h v ∈ cells

theorem level_grid (hc : IsCompact K₀) (hs : K₀ ⊆ interior K) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Nonempty (LevelGrid K₀ K h) := by
  classical
  obtain ⟨ε,hε,hp⟩ := hc.exists_thickening_subset_open isOpen_interior hs
  obtain ⟨x,hx⟩ := hc.bddBelow
  obtain ⟨y,hy⟩ := hc.bddAbove
  filter_upwards [eventually_small,below_eventually (2*Real.pi) hε] with h hh hd
  have hmono : Monotone (nearestLevel h) := fun a b ha => Int.floor_mono
    (div_le_div_of_nonneg_right (add_le_add_left ha _) (by have := hh.1; positivity))
  have hf : (nearestLevel h '' K₀).Finite :=
    (finite_Icc (nearestLevel h x) (nearestLevel h y)).subset
      (image_subset_iff.mpr fun _ hz => ⟨hmono (hx hz),hmono (hy hz)⟩)
  refine ⟨hf.toFinset,hh.1,hh.2,?_,fun v hv => hf.mem_toFinset.mpr (mem_image_of_mem _ hv)⟩
  intro k hk w hw
  obtain ⟨v,hv,rfl⟩ := hf.mem_toFinset.mp hk
  have hw' := cell_radius hw
  have hv' := cell_radius ((cell_iff hh.1).mpr (rfl : nearestLevel h v = nearestLevel h v))
  apply interior_subset
  apply hp
  refine mem_thickening_iff.mpr ⟨v,hv,?_⟩
  rw [Real.dist_eq]
  linarith [abs_sub_le w (meshLevel h (nearestLevel h v)) v,abs_sub_comm v (meshLevel h (nearestLevel h v))]

end SingleControl.Signed
