module

public import Planar.InteriorProof.Orbit
public import Planar.InteriorProof.PropPaths
public import Planar.InteriorProof.Point
public import Planar.InteriorProof.WallExtension

/-!
# The two physical rotation paths and the moment conclusion

Only two kinds of nonconstant background occur. The first rotates the
two smaller vortices together. The second rotates a negative copy of
the smallest vortex about a permitted centre. Invariance is never
applied to any of the individual summands.
-/
@[expose] public noncomputable section
namespace Planar.Interior.Shifts
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {a : ℝ} {z : Plane}
  {R : Returns.Rule (X Ω)} {w : X Ω}

def secondOrbit (dom : Domain Ω Γ) (a : ℝ) (z : Plane) (d p u : ℂ) :=
  smaller dom a z (d/a) - middle dom a (z+Profile.c a) -
    vortex dom (Seed.stream (a/1000)) (center z (Rotations.turn d u p))

structure RotationsData (dom : Domain Ω Γ) (a : ℝ) (z : Plane)
    (R : Returns.Rule (X Ω)) : Prop where
  joint : PeriodicEvolution R (fun t => large dom a z + smaller dom a z (phase t))
  single : ∀ d ∈ Centres.permitted a, ∀ p : ℂ, a/160 ≤ ‖p-d‖ → ‖p-d‖ < 7*(a/160) →
    PeriodicEvolution R (fun t => secondOrbit dom a z d p (phase t))

theorem rotation_differences (ha : 0 < a) (hΩ : disk z (3*a) ⊆ Ω)
    (hw : ⇑(val Ω w) =ᵐ[volume.restrict Ω] Profile.W a z)
    (hrot : RotationsData dom a z R) :
    ∃ y : Plane, disk y (4*(a/160)) ⊆ Ω ∧
      (∀ x ∈ disk y (4*(a/160)), (a/160)^2 < Profile.sq (x-(z+Profile.p a))) ∧
      ∀ x ∈ disk y (3*(a/160)), vortex dom (Seed.stream (a/1000)) x -
        vortex dom (Seed.stream (a/1000)) (z+Profile.p a) ∈ Returns.generated R {w} := by
  have he := Returns.stable R {w}
  have h0 : large dom a z + smaller dom a z 1 ∈ Returns.generated R {w} := by
    simp only [smaller,one_mul,center_c,center_p,← add_assoc]
    rw [decomposition dom ha hΩ hw]
    exact Returns.contains R {w} (mem_singleton w)
  refine centers (A := large dom a z) (M := middle dom a (z + Profile.c a))
    (U := smaller dom a z) ha hΩ ?_ ?_ ?_
  · rw [decomposition dom ha hΩ hw]
    exact Returns.contains R {w} (mem_singleton w)
  · exact circle_return (Q := fun u => large dom a z + smaller dom a z u) hrot.joint he h0
  intro d hd F _ b hb hl hu hstart
  have h₁ : secondOrbit dom a z d (F (Centres.p a)) 1 ∈ Returns.generated R {w} := by
    simp only [secondOrbit,Rotations.turn,one_mul,add_sub_cancel]
    exact hstart
  exact circle_return (Q := secondOrbit dom a z d (F (Centres.p a)))
    (hrot.single d hd _ hl hu) he h₁ b hb

theorem physical_classification (ha : 0 < a) (hΩ : disk z (3*a) ⊆ Ω)
    (hw : ⇑(val Ω w) =ᵐ[volume.restrict Ω] Profile.W a z)
    (hrot : RotationsData dom a z R)
    (hpath : ∀ D : Set Plane, IsOpen D → D ⊆ Ω → Tests.PhysicalPaths dom D R) :
    Propagates (Returns.generated R {w}) ∧ Nonempty (TraceData (Returns.generated R {w})) := by
  obtain ⟨y,hy,hsep,hmove⟩ := rotation_differences ha hΩ hw hrot
  have hρ : 0 < a/160 := by positivity
  have hr : 0 < a/1000 := by positivity
  have hh : a/1000 < a/160 := by linarith
  have h₀ := seed_inside (k := Seed.stream (a/1000)) ha hΩ (fun _ => Seed.stream_support)
  have hc := Returns.closed R {w}
  have he := Returns.stable R {w}
  have hm := translated_pairs hc he (hpath Ω dom.isOpen Subset.rfl).paths
    hr hh (Seed.stream_smooth _) (Seed.stream_compact hr) (fun _ => Seed.stream_support)
    (Seed.self_zero _) h₀ hy hsep hmove
  let D := disk y (a/160-a/1000)
  have ho : IsOpen D := disk_open _ _
  have hn : D.Nonempty := disk_nonempty _ (sub_pos.mpr hh)
  have hd : D ⊆ Ω := by
    intro x hx
    apply hy
    rw [mem_disk (by positivity)]
    exact ((mem_disk (sub_pos.mpr hh)).mp hx).trans (by linarith)
  have hl := seed_local dom hc hr hh hd hm
  obtain ⟨G,hG⟩ := wallGeometry_disc dom
  exact Tests.classification ho hd hn hl (Tests.traceRich dom ho hn hd hG) hG.flux
    (Tests.allValues dom ho hd hn) (hpath D ho hd).paths hc he

end Planar.Interior.Shifts
