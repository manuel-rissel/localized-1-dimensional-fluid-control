module
public import Planar.InteriorProof.Values

/-! # Removing finitely many disjoint closed balls about prescribed points -/

@[expose] public noncomputable section
namespace SingleControl.InteriorBridge
open Metric Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ D : Set Plane} {ι : Type} [Fintype ι] {x : ι → Plane} {r : ℝ}

def holes (x : ι → Plane) (r : ℝ) := ⋃ i, closedBall (x i) r

theorem holes_closed : IsClosed (holes x r) :=
  isClosed_iUnion_of_finite fun _ => isClosed_closedBall

/-- The factor three leaves an open buffer for the cutoff around each point. -/
structure Excise (Ω D : Set Plane) (x : ι → Plane) (r : ℝ) : Prop where
  pos : 0 < r
  inside : ∀ i, closedBall (x i) (3*r) ⊆ Ω
  apart : ∀ i j, i ≠ j → 4*r < dist (x i) (x j)
  remaining : (D \ holes x r).Nonempty

theorem excise (ho : IsOpen Ω) (hD : IsOpen D) (hne : D.Nonempty)
    (hx : ∀ i, x i ∈ Ω) (hin : Function.Injective x) :
    ∃ r, Excise Ω D x r := by
  obtain ⟨z,hz⟩ := hne
  have hh : ¬D ⊆ range x :=
    fun h => infinite_of_mem_nhds z (hD.mem_nhds hz) ((finite_range x).subset h)
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hh
  have he : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ i,
      closedBall (x i) (3*s) ⊆ Ω ∧ s < dist y (x i) ∧
        ∀ j, i ≠ j → 4*s < dist (x i) (x j) := by
    apply eventually_all.mpr
    intro i
    obtain ⟨d,hd,hb⟩ := Metric.isOpen_iff.mp ho (x i) (hx i)
    have hp : 0 < dist y (x i) := dist_pos.mpr (fun h => hy' ⟨i,h.symm⟩)
    have hm : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ j, i ≠ j → 4*s < dist (x i) (x j) := by
      apply eventually_all.mpr
      intro j
      by_cases h : i = j
      · exact Eventually.of_forall fun _ hn => False.elim (hn h)
      have hδ := div_pos (dist_pos.mpr (hin.ne h)) (by norm_num : (0:ℝ) < 4)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with s hs
      exact fun _ => by linarith [show s < dist (x i) (x j)/4 from hs]
    filter_upwards [hm,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos hd (by norm_num : (0:ℝ) < 3)))]
      with s hs hu hv
    exact ⟨(closedBall_subset_ball (show 3*s < d by linarith [show s < d/3 from hv])).trans hb,
      hu,hs⟩
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,h⟩ := (hp.and he).exists
  refine ⟨s,hs,fun i => (h i).1,fun i => (h i).2.2,y,hy,?_⟩
  intro hm
  obtain ⟨i,hi⟩ := mem_iUnion.mp hm
  exact (h i).2.1.not_ge (mem_closedBall.mp hi)

omit [Fintype ι] in
theorem Excise.away (h : Excise Ω D x r) {i j : ι} (hi : i ≠ j)
    {z : Plane} (hz : z ∈ closedBall (x i) (3*r)) : z ∉ closedBall (x j) r := by
  intro ht
  have h₁ := mem_closedBall.mp hz
  have h₂ := mem_closedBall.mp ht
  rw [dist_comm] at h₁
  linarith [h.apart i j hi,dist_triangle (x i) z (x j)]

theorem Excise.connected (h : Excise Ω D x r) (hc : IsPreconnected Ω) :
    IsPreconnected (Ω \ holes x r) := by
  classical
  have hh (s : Finset ι) : IsPreconnected (Ω \ ⋃ i ∈ s, closedBall (x i) r) := by
    induction s using Finset.induction_on with
    | empty => simpa using hc
    | @insert i s hi ih =>
      have hb : closedBall (x i) (3*r) ⊆ Ω \ ⋃ j ∈ s, closedBall (x j) r := by
        intro z hz
        refine ⟨h.inside _ hz,?_⟩
        intro he
        obtain ⟨j,hj,ht⟩ := mem_iUnion₂.mp he
        exact h.away (show i ≠ j from fun e => hi (e.symm ▸ hj)) hz ht
      convert puncture_connected ih (show r < 3*r by linarith [h.pos]) hb using 1
      ext z
      simp [and_left_comm,and_comm]
  simpa [holes] using hh Finset.univ

end SingleControl.InteriorBridge
