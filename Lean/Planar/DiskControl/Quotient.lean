module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.DiskControl.Moments

/-! # The possible one-dimensional obstruction in the energy norm -/

@[expose] public noncomputable section
namespace Planar.Interior.DiskControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {E : Submodule ℝ (X Ω)} {dom : Domain Ω Γ} {v : X Ω}
  {L : Solenoidal Ω →L[ℝ] ℝ}
  {K : Type} [MetricSpace K] [CompactSpace K] {D : Set C(K,X Ω)}

open FlowAnalysis.Separation

/-- Closure in the kinetic energy norm of the directions available in X. -/
def space (E : Submodule ℝ (X Ω)) :=
  (E.map (energy Ω).toLinearMap).topologicalClosure

theorem lift_mem {x : X Ω} (hx : x ∈ E) : energy Ω x ∈ space E :=
  Submodule.le_topologicalClosure _ ⟨x,hx,rfl⟩

theorem vanishes (h : MomentForm E) (hc : IsClosed (E : Set (X Ω)))
    (hz : circulation v = 0) (hm : ∀ o, moment o v = 0) : v ∈ E := by
  apply (mem_iff_all_annihilators_vanish E hc v).mpr
  intro f hf
  rcases h f hf with ⟨d,he⟩ | ⟨o,_,d,e,he⟩
  · rw [he,hz,mul_zero]
  · rw [he,hz,hm,mul_zero,mul_zero,add_zero]

theorem larger {A : Submodule ℝ (X Ω)} (h : MomentForm E) (ha : E ≤ A) :
    MomentForm A :=
  fun L hL => h L (fun _ hx => hL _ (ha hx))

/-- Any closed enlargement in energy containing one further circular
direction must equal the whole space. -/
theorem span_dense (dom : Domain Ω Γ) (h : MomentForm E)
    (hz : circulation v = 0) (hm : ∀ o, moment o v ≠ 0)
    (A : Submodule ℝ (Solenoidal Ω)) (hc : IsClosed (A : Set (Solenoidal Ω)))
    (he : space E ≤ A) (hv : energy Ω v ∈ A) : A = ⊤ := by
  let B := A.comap (energy Ω).toLinearMap
  have hb : IsClosed (B : Set (X Ω)) := hc.preimage (energy Ω).continuous
  have hi : E ≤ B := fun _ hx => he (lift_mem hx)
  have hd := energy_dense dom B (eliminate_moment B hb (larger h hi)
    (fun o _ => ⟨v,hv,hz,hm o⟩))
  refine top_unique (fun y _ => closure_minimal ?_ hc (hd y))
  rintro _ ⟨x,hx,rfl⟩
  exact hx

/-- If the energy closure is proper, normalize the unique missing
coordinate at the Laplacian of the chosen circular field. -/
structure Coordinate (E : Submodule ℝ (X Ω)) (L : Solenoidal Ω →L[ℝ] ℝ)
    (v : X Ω) : Prop where
  unit : L (energy Ω v) = 1
  kernel : LinearMap.ker L.toLinearMap = space E

theorem coordinate (dom : Domain Ω Γ) (h : MomentForm E) (hn : space E ≠ ⊤)
    (hz : circulation v = 0) (hm : ∀ o, moment o v ≠ 0) :
    ∃ L, Coordinate E L v := by
  have hc : IsClosed (space E : Set (Solenoidal Ω)) :=
    Submodule.isClosed_topologicalClosure _
  have hne : energy Ω v ∉ space E :=
    fun hv => hn (span_dense dom h hz hm _ hc le_rfl hv)
  obtain ⟨f,hf,hv⟩ := exists_annihilator_of_not_mem _ hc _ hne
  let L := (f (energy Ω v))⁻¹ • f
  have hu : L (energy Ω v) = 1 := by
    unfold L
    rw [smul_apply,smul_eq_mul,inv_mul_cancel₀ hv]
  have ha : space E ≤ LinearMap.ker L.toLinearMap := by
    intro x hx
    change L x = 0
    simp [L,hf _ hx]
  refine ⟨L,hu,le_antisymm ?_ ha⟩
  let P := ContinuousLinearMap.id ℝ (Solenoidal Ω) - L.smulRight (energy Ω v)
  have ep (x) : P x = x - L x • energy Ω v := rfl
  let A := (space E).comap P.toLinearMap
  have hp (x : Solenoidal Ω) (hx : L x = 0) : P x = x := by simp [ep,hx]
  have hi : space E ≤ A := by
    intro x hx
    change P x ∈ space E
    rwa [hp _ (ha hx)]
  have hev : energy Ω v ∈ A := by
    change P _ ∈ space E
    rw [ep,hu,one_smul,sub_self]
    exact Submodule.zero_mem _
  have ht := span_dense dom h hz hm A (hc.preimage P.continuous) hi hev
  intro x hx
  have h' : P x ∈ space E := show x ∈ A from ht.symm ▸ Submodule.mem_top
  rwa [hp _ hx] at h'

theorem Coordinate.off (h : Coordinate E L v) (x : X Ω) (hx : x ∈ E) :
    L (energy Ω x) = 0 := by
  change energy Ω x ∈ LinearMap.ker L.toLinearMap
  rw [h.kernel]
  exact lift_mem hx

open Shifts
variable {o : Plane} {R : ℝ} {p f g : Plane → ℝ} {dom : Domain Ω Γ}
local notation "μ" => volume.restrict Ω
open Passage
open WallEvolution (state)
variable {U V Z P Q : Data Ω}

structure Pair (dom : Domain Ω Γ) (E : Submodule ℝ (X Ω))
    (L : Solenoidal Ω →L[ℝ] ℝ) (U V : Data Ω) : Prop where
  one : U ∈ valid dom
  two : V ∈ valid dom
  next : U.2.2.2 = V.1
  zero : L (energy Ω (state dom U)) = 0
  coord : Coordinate E L (state dom V)
  uu : Quiet U U
  uv : Quiet U V
  vu : Quiet V U
  vv : Quiet V V

/-- Subtract a multiple of ΔU to cancel the missing coordinate in U.
The same adjustment in ΔU adds a multiple of Δ²U, which is invisible
to the coordinate. This avoids normalizing two annular integrals. -/
theorem pair (dom : Domain Ω Γ) (ho : diskAt Ω o) (h : MomentForm E)
    (hc : IsClosed (E : Set (X Ω))) (hn : space E ≠ ⊤) :
    ∃ L U V, Pair dom E L U V := by
  obtain ⟨U,V,Z,a⟩ := chain dom ho
  obtain ⟨L,hl⟩ := coordinate dom h hn a.mass a.nonzero
  have hz := hl.off _ (vanishes h hc a.zero a.vanishes)
  let b := L (energy Ω (state dom U))
  have hs (P Q : Data Ω) : L (energy Ω (state dom (P - b • Q))) =
      L (energy Ω (state dom P)) - b * L (energy Ω (state dom Q)) := by
    simp only [state,Prod.fst_sub,Prod.smul_fst,map_sub,map_smul,smul_eq_mul]
  refine ⟨L,U - b • V,V - b • Z,
    (valid dom).sub_mem a.first.1 ((valid dom).smul_mem _ a.second.1),
    (valid dom).sub_mem a.second.1 ((valid dom).smul_mem _ a.third.1),
    ?_,?_,⟨?_,hl.kernel⟩,?_,?_,?_,?_⟩
  · simp only [Prod.snd_sub,Prod.smul_snd,Prod.fst_sub,Prod.smul_fst,a.next,a.last]
  · rw [hs,hl.unit,mul_one]
    exact sub_self _
  · rw [hs,hz,mul_zero,sub_zero,hl.unit]
  · exact Quiet.mix _ (a.first.quiet a.first) (a.second.quiet a.first)
      (a.first.quiet a.second) (a.second.quiet a.second)
  · exact Quiet.mix _ (a.first.quiet a.second) (a.second.quiet a.second)
      (a.first.quiet a.third) (a.second.quiet a.third)
  · exact Quiet.mix _ (a.second.quiet a.first) (a.third.quiet a.first)
      (a.second.quiet a.second) (a.third.quiet a.second)
  · exact Quiet.mix _ (a.second.quiet a.second) (a.third.quiet a.second)
      (a.second.quiet a.third) (a.third.quiet a.third)

end Planar.Interior.DiskControl
