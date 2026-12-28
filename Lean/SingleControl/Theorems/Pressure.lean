module
public import SingleControl.Theorems.Main
public import SingleControl.ConservativeMomentum
public import SingleControl.ForceFubini

/-! # Pressure for the controlled interior velocity

The homogeneous velocity has exactly the Green identities of a wall motion
with zero amplitude. Thus the physical pressure theorem applies to the
very same solution and the full body force.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open scoped Topology ContDiff InnerProductSpace
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω}

/-- Equip a homogeneous interior flow with its zero wall signals. -/
def homogeneous {c : Arcs Ω Γ} (p : Densities c) (u : Planar.Interior.InteriorFlow Ω ν T F) :
    Wall.Motion p p.u ν T F 0 where
  U := u.U
  u := u.u
  vort := u.ω
  Dvort := u.Dω
  continuous := u.continuous
  energy := u.energy
  value := u.value
  curl := u.curl
  curl_continuous := u.curl_continuous
  curl_energy := u.curl_energy
  momentum := u.momentum
  normal := by
    intro t ht ψ hψ hc
    simpa using (mem_solenoidal_iff Ω _).mp (u.tangent t ht) ψ hψ hc
  vorticity := by
    filter_upwards [u.wall] with t ht
    intro i ψ hψ hc
    simpa using ht i ψ hψ hc

theorem interior_momentum (d : Interior.SmoothDomain Ω)
    (u : Planar.Interior.InteriorFlow Ω ν T F) (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) :
    ∃ p, Pressure.MomentumWithPressure ν T u.U
      (fun t => Wall.Kinetic.vectorField (fun i => u.Dω i t)) F p := by
  obtain ⟨c⟩ := Wall.choose_arcs d.wall
  exact Pressure.motion_momentum d.wall (homogeneous (Wall.standardDensities c) u) hf

theorem load_memLp {α : ℝ → ℝ} (h : Continuous α) (W : H Ω)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) :
    MemLp (fun t => F t + α t • W) 2 (volume.restrict (Ioo 0 T)) :=
  hf.add ((h.smul continuous_const).continuousOn.memLp_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self)

end SingleControl.Theorems
