module

public import SingleControl.Theorems.PrimalWallLens
public import SingleControl.Theorems.RankTransportShort
public import SingleControl.Theorems.PrimalWallCoast

/-! # From short-time support transport and the disk count to endpoint density -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.PrimalWall
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Shifts TwoDisk WallEvolution Passage Dependency
open scoped Topology

variable {Ω Γ : Set Plane} {ι K : Type} [Fintype ι] [MetricSpace K] [CompactSpace K]
  {T ν a : ℝ} {F : ℝ → H Ω} {w : ι → X Ω} {v : X Ω}
  {z : Plane} {kind : Energy.Forcing}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- The patch is obtained inside the actual generated space by projecting
the overlap stress of translates of the prescribed circular seed. -/
theorem generated_patch (dom : Domain Ω Γ) (ha : 0 < a) (hi : disk z (3*a) ⊆ Ω)
    (hv : ⇑(val Ω v) =ᵐ[volume.restrict Ω]
      vectorEquiv ∘ moveChart z (Dependency.outer a + middle a + seed a)) (kind : Energy.Forcing) :
    Energy.Local (Energy.identity Ω)
      (Energy.space dom (Energy.identity Ω) kind (range fun _ : Unit => v)) := by
  rw [range_const]
  obtain ⟨h,hc,hs⟩ := Energy.admissible_space dom (Energy.identity Ω) kind {v}
  obtain ⟨y,hy,hl⟩ := patch dom ha hi hc hs.pull ⟨v,h v (mem_singleton v),hv⟩
  exact ⟨y,a/320,by positivity,hy,hl⟩

omit [Fintype ι] in
/-- The primal quotient argument produces the wall polynomial. The trace
test then leaves only circulation and the possible disk obstruction. -/
theorem moments (dom : Domain Ω Γ)
    (hl : Energy.Local (Energy.identity Ω)
      (Energy.space dom (Energy.identity Ω) kind (range w))) :
    MomentForm (Energy.space dom (Energy.identity Ω) kind (range w)) := by
  obtain ⟨_,hc,hs⟩ := Energy.admissible_space dom (Energy.identity Ω) kind (range w)
  have hp := (RankTransport.bounded_by_support dom hc hs hl).2.2.2.2
  obtain ⟨p,r,hr,hi,h⟩ := hl
  have ho := disk_open p r
  have hn := disk_nonempty p hr
  have hsub := subset_closure.trans hi
  have hav := (tests_le_iff dom).mpr ((lemma_6_1 dom hr hsub hc).mp h)
  obtain ⟨G,hG⟩ := wallGeometry_disc dom
  obtain ⟨d⟩ := Tests.traceData hsub hav (Tests.traceRich dom ho hn hsub hG)
    hG.flux (constant_paths dom _).paths hc (AngularExample.constant_stable hs.pull)
  exact moment_form_of_traces dom hp d

/-- The last free interval upgrades every generated translation on every
prefix. This supplies exactly the strong shifts needed by the disk argument. -/
theorem dense (dom : Domain Ω Γ) (hw : FixedWall.Profiles w)
    (hl : Energy.Local (Energy.identity Ω)
      (Energy.space dom (Energy.identity Ω) kind (range w)))
    (hν : 0 < ν) (hT : 0 < T) (hf : MemLp F 2 τ) (y : C(K,X Ω)) :
    Dense (Multiple.family K ν T y F w) := by
  have hc := (Energy.admissible_space dom (Energy.identity Ω) kind (range w)).2.1
  refine FixedWall.dense_of_moments dom hν hT hf y hc (moments dom hl) ?_
  intro d hd hd'
  exact strong_directions dom hw hν hd
    (hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hd'))) y kind

end SingleControl.Theorems.PrimalWall
