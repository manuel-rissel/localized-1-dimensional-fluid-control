module
public import SingleControl.FoldRoom
public import Boundary.GreenCoordinates

/-! # Each smooth image occupies the full local interior side away from collisions -/

@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Separate SingleControl.Tied
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι} {Q : Placement F}
  {x : Plane} {C : ι → ℝ}

open Metric

/-- There is no regularity requirement on the common component. Near a
frontier point with no local interior collisions, a connected half-ball
of any one smooth image must lie inside the common component. -/
theorem Room.local_side (r : Room Q) (hx : x ∈ closure r.D) (j : ι)
    (hw : (Q.S j).act x ∈ frontier Ω)
    (hh : ∀ᶠ y in 𝓝 x, y ∈ frontier r.D → (Q.S j).act y ∉ Ω) :
    ∀ᶠ y in 𝓝 x, (Q.S j).act y ∈ Ω ↔ y ∈ r.D := by
  let S := Q.S j
  obtain ⟨P,hP⟩ := Green.wall_patch dom hw
  let f := S.inv ∘ P.B
  let g := P.F ∘ S.act
  have hf : Continuous f := S.homeo.symm.continuous.comp P.smoothB.continuous
  have hg : Continuous g := P.smoothF.continuous.comp S.cont
  have hfg (y : Plane) (hy : S.act y ∈ P.U) : f (g y) = y :=
    (congrArg S.inv (P.left hy)).trans (S.left y)
  have ht : Tendsto f (𝓝 (g x)) (𝓝 x) := by
    simpa only [hfg x hP] using hf.tendsto (g x)
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (P.openV.mem_nhds (P.forward hP)) (ht.eventually hh))
  let A := ball (g x) ε ∩ {w : Plane | w.1 < 0}
  have hA : Convex ℝ A := (convex_ball _ _).inter
    (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear 0)
  let M := f '' A
  have hc : IsPreconnected M := hA.isPreconnected.image f hf.continuousOn
  have near : ∀ᶠ y in 𝓝 x, S.act y ∈ Ω → y ∈ M := by
    filter_upwards [(hg.tendsto x).eventually (ball_mem_nhds _ hε),
      (S.cont.tendsto x).eventually (P.openU.eventually_mem hP)] with y hy hy'
    intro hm
    have hz : P.B (g y) ∈ Ω := (P.left hy').symm ▸ hm
    exact ⟨g y,⟨hy,(P.sign _ (P.forward hy')).mp hz⟩,hfg y hy'⟩
  obtain ⟨z,hz,hz'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually near).exists
  have hi : M ⊆ r.D := by
    apply hc.subset_of_closure_inter_subset r.openD ⟨z,hz' (r.maps j hz),hz⟩
    rintro _ ⟨hy,w,hw',rfl⟩
    obtain ⟨hv,hn⟩ := hb hw'.1
    by_contra h
    apply hn ⟨hy,fun hi => h (interior_subset hi)⟩
    change S.act (S.inv (P.B w)) ∈ Ω
    rw [S.right]
    exact (P.sign _ hv).mpr hw'.2
  exact near.mono fun _ h => ⟨fun h' => hi (h h'),fun h' => r.maps j h'⟩

end SingleControl.Fold
