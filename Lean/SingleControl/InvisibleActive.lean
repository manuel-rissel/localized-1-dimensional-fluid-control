module
public import SingleControl.InvisibleExtension
public import SingleControl.ConeHeatObserve
public import Boundary.AtlasValue

/-! # Infinitely many active Dirichlet eigenspaces for a nonzero trace -/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}

open EndpointRank Planar.ArcControl

variable {c : Arcs Ω Γ} {φ : ℝ → ℝ} {Z : Scalar Ω}

theorem extension_ne (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0)
    (hZ : HarmonicExtension c φ Z) : Z ≠ 0 := by
  obtain ⟨s,_,hs,hi,_⟩ := hZ
  obtain ⟨y,hy⟩ := hne
  have h : y ∈ Ioo 0 c.L := by_contra fun h => hy (hφ.off y h)
  intro hz
  rw [hz] at hs
  have he := Cone.Passive.eq_of_ae dom s.smooth.continuous.continuousOn
    (continuousOn_const (c := (0:ℝ))) (hs.symm.trans (Lp.coeFn_zero ℝ 2 (volume.restrict Ω)))
  exact hy ((hi y h).symm.trans (he (inlet_wall dom c h).1))

theorem harmonic_graph_zero (dom : Domain Ω Γ) (hZ : HarmonicExtension c φ Z)
    {G : H Ω} (hg : DirichletGraph Z G) : Z = 0 := by
  obtain ⟨s,hu,hs,_⟩ := hZ
  have he := hg.zeroTrace.classical dom.isOpen dom.bounded s.smooth hs
  have hh := harmonic_gradient dom hu he hg
  rw [inner_self_eq_zero] at hh
  rw [hh] at hg
  exact hg.value_unique ⟨fun _ => 0,tendsto_const_nhds,by simp⟩

variable (m : DirichletModes Ω)

theorem block_graph (r : ℝ) (Z : Scalar Ω) : ∃ G, DirichletGraph (block m r Z) G := by
  rw [block_apply]
  exact ⟨_,Galerkin.graph m (level m r) (fun i _ => ⟪m.e i,Z⟫_ℝ) 0⟩

theorem sum_block_graph (s : Finset ℝ) (Z : Scalar Ω) :
    ∃ G, DirichletGraph (∑ r ∈ s,block m r Z) G := by
  classical
  have h0 : DirichletGraph (0 : Scalar Ω) 0 := ⟨fun _ => 0,tendsto_const_nhds,by simp⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simpa using h0⟩
  | @insert r s hr ih =>
    obtain ⟨G,hG⟩ := ih
    obtain ⟨D,hD⟩ := block_graph m r Z
    rw [Finset.sum_insert hr]
    exact ⟨_,by simpa using hD.sub (h0.sub hG)⟩

theorem infinite_blocks (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0)
    (hZ : HarmonicExtension c φ Z) : {r | block m r Z ≠ 0}.Infinite := by
  intro hf
  have he : Z = ∑ r ∈ hf.toFinset,block m r Z :=
    (block_sum m Z).unique (hasSum_sum_of_ne_finset_zero (fun r hr => by
      exact by_contra fun h => hr (hf.mem_toFinset.mpr h)))
  obtain ⟨G,hG⟩ := sum_block_graph m hf.toFinset Z
  rw [← he] at hG
  exact extension_ne dom hφ hne hZ (harmonic_graph_zero dom hZ hG)

end SingleControl.Invisible
