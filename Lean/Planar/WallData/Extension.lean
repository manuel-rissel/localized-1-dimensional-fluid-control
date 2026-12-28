module

public import Planar.WallData.Orbit
public import Boundary.SmoothCutoff

/-! # A fixed smooth extension from periodic arclength coordinates -/

@[expose] public noncomputable section
namespace Planar.WallData
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Planar.FreeControl
open scoped ENNReal
variable {dom : Domain Ω Γ} {ν T t : ℝ} {F : ℝ → H Ω}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {Q : Type*} [TopologicalSpace Q] {P : Type*} [TopologicalSpace P]

variable {ψ : Plane → ℝ}
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

open Planar.ArcControl
variable {x : Plane} {f g q : Plane → ℝ}

variable {c : Wall dom}

/-- A fixed finite sum of evaluations at smooth local coordinates
multiplied by smooth cutoffs. This description will also give parameter
continuity of the extension and its derivatives. -/
inductive Formula : ((ℝ → ℝ) → Plane → ℝ) → Prop
  | eval {k : Plane → ℝ} (h : ContDiff ℝ ∞ k) : Formula (fun u => u ∘ k)
  | plus {B C} (h : Formula B) (g : Formula C) : Formula (fun u => B u + C u)
  | times {B} {a : Plane → ℝ} (ha : ContDiff ℝ ∞ a) (h : Formula B) :
      Formula (fun u => a * B u)

theorem Formula.zero : Formula (fun _ => 0) := by
  simpa using Formula.times (a := (0 : Plane → ℝ)) contDiff_const
    (Formula.eval (k := (0 : Plane → ℝ)) contDiff_const)

structure Extension (c : Wall dom) where
  apply : (ℝ → ℝ) → Plane → ℝ
  formula : Formula apply
  right : ∀ u, Function.Periodic u c.L → ∀ t, apply u (c.path t) = u t

theorem Wall.local_coordinate (c : Wall dom) (hx : x ∈ frontier Ω) :
    ∃ (k : Plane → ℝ), ContDiff ℝ ∞ k ∧
      ∀ᶠ z in 𝓝 x, z ∈ frontier Ω → c.path (k z) = z := by
  obtain ⟨s,_,hs⟩ := c.covers hx
  obtain ⟨f,_,hf,he,_⟩ := c.w.coordinate hx
  obtain ⟨U,hU,h₀,hxU⟩ := mem_nhds_iff.mp hf
  obtain ⟨V,hV,hxV,hVU,hk⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton h₀ (singleton_subset_iff.mpr hxU)
  obtain ⟨k,hk,_,_,ha,_⟩ := smooth_restriction hk h₀ hVU
    (show ContDiffOn ℝ ∞ f U from fun y hy => (show ContDiffAt ℝ ∞ f y from hU hy).contDiffWithinAt)
  refine ⟨fun y => k y + s,hk.add contDiff_const,?_⟩
  filter_upwards [he,hV.eventually_mem (singleton_subset_iff.mp hxV)] with y hh hy hw
  rw [ha (subset_closure hy),path,c.w.path_add,show c.w.path c.x s = x from hs]
  exact hh hw

private def Piece (c : Wall dom) (s : Set Plane) : Prop :=
  ∃ (a : Plane → ℝ) (B : (ℝ → ℝ) → Plane → ℝ), ContDiff ℝ ∞ a ∧ Formula B ∧
    (∀ y ∈ s, a y = 1) ∧ ∀ u, Function.Periodic u c.L → ∀ t, B u (c.path t) = a (c.path t)*u t

private theorem local_piece (c : Wall dom) (hx : x ∈ frontier Ω) :
    ∃ t ∈ 𝓝[frontier Ω] x, Piece c t := by
  obtain ⟨k,hk,he⟩ := c.local_coordinate hx
  obtain ⟨U,hU,h₀,hxU⟩ := mem_nhds_iff.mp he
  obtain ⟨V,hV,hxV,hVU,_⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton h₀ (singleton_subset_iff.mpr hxU)
  obtain ⟨a,ha,_,hs,h₁⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) h₀ isClosed_closure hVU
  refine ⟨V,mem_nhdsWithin_of_mem_nhds (hV.mem_nhds (singleton_subset_iff.mp hxV)),
    a,_,ha,.times ha (.eval hk),fun y hy => (h₁ y).mp (subset_closure hy),?_⟩
  intro u hu t
  change a (c.path t) * u (k (c.path t)) = _
  by_cases h : a (c.path t) = 0
  · simp [h]
  have hm : c.path t ∈ U := hs ▸ (show c.path t ∈ Function.support a from h)
  obtain ⟨n,hn⟩ := c.congr (hU hm (c.mem t))
  rw [hn,hu.zsmul n t]

theorem Wall.extension (c : Wall dom) : Nonempty (Extension c) := by
  have hk := dom.bounded.isCompact_closure.of_isClosed_subset
    isClosed_frontier (frontier_subset_closure (s := Ω))
  suffices Piece c (frontier Ω) by
    obtain ⟨a,B,_,h,h₁,he⟩ := this
    exact ⟨B,h,fun u hu t => by rw [he u hu,h₁ _ (c.mem t),one_mul]⟩
  apply hk.induction_on (p := Piece c)
  · exact ⟨0,_,contDiff_const,Formula.zero,by simp,by simp⟩
  · rintro s t hst ⟨a,B,ha,hb,h,he⟩
    exact ⟨a,B,ha,hb,fun y hy => h y (hst hy),he⟩
  · rintro s t ⟨a,B,ha,hb,h₁,he⟩ ⟨b,C,hb',hc,h₂,hf⟩
    refine ⟨fun y => a y + (1-a y)*b y,_,ha.add ((contDiff_const.sub ha).mul hb'),
      hb.plus (.times (a := fun y => 1-a y) (contDiff_const.sub ha) hc),?_,?_⟩
    · rintro y (hy|hy)
      · simp [h₁ y hy]
      · simp [h₂ y hy]
    · intro u hu r
      simp only [Pi.add_apply,Pi.mul_apply,he u hu,hf u hu]
      ring
  · exact fun _ hx => local_piece c hx

end Planar.WallData
