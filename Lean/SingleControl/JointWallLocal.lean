module
public import SingleControl.JointWallInjectable
public import Planar.GeneralPulse.GlobalTrace
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Selecting one nonnegative smooth inlet trace for the physical injection -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


open Planar.WallData (read read_ae)
variable {G : ℝ → H Ω} {z' : ℝ → Scalar Ω} {g : Signals c d}


variable {A : K → ℝ → ℝ} {f : Drive Ω d} {M C : ℝ} {l : VelocityInterpolation Ω C}


variable {J : Set ℝ} {L : Type} [TopologicalSpace L] {B : L → ℝ → ℝ}


/-- The part of local saturation needed here is availability for a
single trace at a time. All real multiples of its time coefficient are
allowed, with no sign condition. -/
def LocalTraces (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ) : Prop :=
  ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧ U ⊆ Ioo 0 c.L ∧
    ∀ p : ℝ → ℝ, ContDiff ℝ ∞ p → HasCompactSupport p → tsupport p ⊆ U →
      Available dom c Y φ p

theorem LocalTraces.injectable (h : LocalTraces dom c Y φ) (hY : ProfileLift m Y)
    (hφ : Inlet.Trace c φ) :
    ∃ ψ, ContDiff ℝ ∞ ψ ∧ (∀ x ∈ frontier Ω, 0 ≤ ψ x) ∧ (∃ x ∈ frontier Ω, ψ x ≠ 0) ∧
      Injectable dom c Y φ ψ := by
  obtain ⟨U,ho,⟨y,hy⟩,hi,h⟩ := h
  obtain ⟨V,hV,hv,hv',hk⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton ho (singleton_subset_iff.mpr hy)
  obtain ⟨p,hp,hn,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    hV isClosed_singleton hv
  have hs' : tsupport p ⊆ U := by rwa [tsupport,hs]
  have hav := h p hp (by rwa [HasCompactSupport,tsupport,hs]) hs'
  have hoff (r) (hr : r ∉ Ioo 0 c.L) : p r = 0 :=
    Function.notMem_support.mp fun h' => hr (hi (hs' (subset_tsupport _ h')))
  obtain ⟨ψ,hψ,_,hw,hz⟩ := Planar.GeneralPulse.trace_extension_compact dom hp hoff
  have hwall : OnWall c ψ := fun x hx h' =>
    hz _ hx fun hm => h' ((image_mono subset_union_left) hm)
  have hread : p =ᵐ[Cone.Inlet.ds c] ψ ∘ c.ξ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (show MeasurableSet (region c) from measurableSet_Ioo.union measurableSet_Ioo)]
      with r hr
    exact (hw r hr).symm
  refine ⟨ψ,hψ,?_,?_,hav.injectable hY hφ hψ.continuous hwall hread⟩
  · intro x hx
    by_cases h' : x ∈ c.ξ '' region c
    · obtain ⟨r,hr,rfl⟩ := h'
      rw [hw _ hr]
      exact (hn (mem_range_self _)).1
    exact (hwall x hx h').ge
  refine ⟨c.ξ y,c.frontier_mem dom (Or.inl (Ioo_subset_Icc_self (hi hy))),?_⟩
  rw [hw y (Or.inl (hi hy)),(he y).mp (mem_singleton y)]
  exact one_ne_zero

theorem LocalTraces.steer_tests (h : LocalTraces dom c Y φ) (hm : Elementary dom c Y φ)
    (hY : ProfileLift m Y) (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    {data : Set (H Ω × (ℝ → H Ω))} (hb : 0 ≤ b) (hbt : b < T)
    (hc : IsCompact P) (hD : Covers P data) (hη : 0 < η) :
    SteerTests dom m φ 1 T b η data := by
  obtain ⟨ψ,hψ,hn,hp,hi⟩ := h.injectable hY hφ
  exact JointWall.steer_tests hm hi hY hφ hne hψ hn hp hb hbt hc hD hη

end SingleControl.JointWall
