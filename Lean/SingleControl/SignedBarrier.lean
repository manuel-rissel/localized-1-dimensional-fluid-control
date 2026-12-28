module
public import SingleControl.SignedNearWall
public import SingleControl.ConeHeatProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Noncontact at every partial time of an elementary leg -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.CollarWave SingleControl.Pulse.Cartesian
open WavePacket WavePacket.Word
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 600000

variable {Ω Γ E N : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {m : Cut.OutwardLift p Y}
  {r t ε δ h u d θ L R T A : ℝ} {f : Frame L} {U K H₀ I : Set ℝ}
  {B : Inlet.Band p t} {q : Window B U u} {F : Finset (Separate.Probe I)}
  {e : Persistent dom B F U} {a : Aligned f c θ} {b : CollarWave.Band f Ω E δ R}
  {W : List (Leg q.levels)} {x y : Plane}


/-- A closed part of the boundary which is relatively open along the
wall inside the indicated region. It may be the full wall or the inlet. -/
structure Barrier (Ω V D : Set Plane) : Prop where
  op : IsOpen V
  closed : IsClosed D
  wall : D ⊆ frontier Ω
  local_wall : ∀ x ∈ D, x ∈ V → ∀ᶠ y in 𝓝 x, y ∈ frontier Ω → y ∈ D

variable {V D : Set Plane} {s : Switched.Stream}

theorem wall_barrier (Ω : Set Plane) (ho : IsOpen V) : Barrier Ω V (frontier Ω) :=
  ⟨ho,isClosed_frontier,Subset.rfl,fun _ _ _ => Eventually.of_forall (fun _ => id)⟩

theorem inlet_barrier (dom : Domain Ω Γ) (p : Densities c) (ho : IsOpen V)
    (hn : c.ξ 0 ∉ V) (hn' : c.ξ c.L ∉ V) : Barrier Ω V (inlet c) := by
  obtain ⟨ζ,hζ,hi,hz⟩ := Cone.Passive.extension dom (Inlet.inlet_trace p)
  refine ⟨ho,inlet_closed c,inlet_on_wall dom c,?_⟩
  rintro _ ⟨u,hu,rfl⟩ hv
  have hm : u ∈ Ioo 0 c.L :=
    ⟨lt_of_le_of_ne hu.1 (fun h => hn (h.symm ▸ hv)),
      lt_of_le_of_ne hu.2 (fun h => hn' (h ▸ hv))⟩
  have hp : 0 < ζ (c.ξ u) := (hi _ hm).symm ▸ p.in_pos u hm
  filter_upwards [hζ.continuous.continuousAt.eventually (lt_mem_nhds hp)] with y hy
  intro hw
  by_contra hn
  exact (show 0 < ζ y from hy).ne' (hz y hw (fun h => hn (image_mono Ioo_subset_Icc_self h)))

theorem Barrier.leg (hB : Barrier Ω V D) (dom : Domain Ω Γ)
    (hreg : interior (closure Ω) = Ω) (g : Extension.Flow (closure Ω) s.ψ)
    (hw : ∀ z ∈ frontier Ω, z ∈ V → s.ψ z = 0) (hx : x ∉ D)
    (ht : ∀ r ∈ Icc (0:ℝ) 1, g.Φ (T*r) x ∈ V) :
    ∀ r ∈ Icc (0:ℝ) 1, g.Φ (T*r) x ∉ D := by
  let γ := fun r => g.Φ (T*r) x
  let S := γ ⁻¹' D
  have hc : Continuous γ := g.joint.continuous.comp
    ((continuous_const.mul continuous_id).prodMk continuous_const)
  have hs : IsClosed S := hB.closed.preimage hc
  have h₁ (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (hm : r ∈ S) : r ∈ interior S := by
    have hw' := near_wall dom hreg g hB.op hw (hB.wall hm) (ht r hr)
    have hs' : Tendsto (fun u => T*u-T*r) (𝓝 r) (𝓝 0) := by
      have hcont : Continuous (fun u : ℝ => T*u-T*r) := by fun_prop
      simpa only [sub_self] using hcont.tendsto r
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hs'.eventually hw',hc.continuousAt.eventually
      (hB.local_wall _ hm (ht r hr))] with u hu hn
    apply hn
    change g.Φ (T*u - T*r) (g.Φ (T*r) x) ∈ frontier Ω ∩ V at hu
    rw [← g.group,sub_add_cancel] at hu
    exact hu.1
  have he : Icc (0:ℝ) 1 ⊆ Sᶜ := by
    refine IsPreconnected.subset_left_of_subset_union hs.isOpen_compl isOpen_interior
      (disjoint_compl_left.mono_right interior_subset)
      (fun r hr => or_iff_not_imp_left.mpr (fun h => h₁ r hr (not_not.mp h)))
      ⟨0,left_mem_Icc.mpr zero_le_one,?_⟩ isPreconnected_Icc
    simpa only [mem_compl_iff,S,mem_preimage,γ,mul_zero,g.identity] using hx
  exact fun _ hr => he hr

end SingleControl.Signed
