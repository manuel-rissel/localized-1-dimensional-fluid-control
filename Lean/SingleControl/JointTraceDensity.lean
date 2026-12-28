module
public import SingleControl.JointTraceDual

/-! # Joint density of interior velocities and wall traces -/
@[expose] public noncomputable section
namespace SingleControl.InteriorBridge.Joint
open Metric Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Tests
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ D : Set Plane} {ι : Type} {x : ι → Plane} {r : ℝ}

variable {dom : Domain Ω Γ} {G : WallGeometry Ω} {K : Scalar Ω →L[ℝ] WallL2}

def joint (dom : Domain Ω Γ) (D : Set Plane) (G : WallGeometry Ω)
    (x : ι → Plane) (hx : ∀ i, x i ∈ Ω) :
    tests dom D →ₗ[ℝ] ((ι → Plane) × WallL2) :=
  (evaluate dom D x hx).prod (τ G)

theorem joint_apply (hk : WallTraceExtension G K) (hx : ∀ i, x i ∈ Ω) (u : tests dom D) :
    joint dom D G x hx u = ((fun i => field u (x i)),K (curl Ω u.val)) :=
  Prod.ext (funext (evaluate_apply dom hx u)) (trace_eq hk u).symm

/-- In angular coordinates the speed is bounded above and below, and
the three moment functionals include that speed as the arclength factor. -/
theorem joint_dense [Fintype ι] (dom : Domain Ω Γ)
    (hD : IsOpen D) (hs : D ⊆ Ω) (hne : D.Nonempty)
    (hx : ∀ i, x i ∈ Ω) (hin : Function.Injective x)
    (hc : AngularParametrized Ω G.γ) (y : ι → Plane) (g : WallL2) :
    (y,g) ∈ (joint dom D G x hx).range.topologicalClosure ↔
      ∀ p : Four, p.radial = 0 → ⟪affineTrace G p,g⟫_ℝ = 0 := by
  obtain ⟨K,hk⟩ := SmoothTrace.extension_exists dom G hc.flux
  let M := (joint dom D G x hx).range
  constructor
  · intro h p hp
    have hcl : IsClosed {u : (ι → Plane) × WallL2 | ⟪affineTrace G p,u.2⟫_ℝ = 0} :=
      isClosed_eq (continuous_const.inner (𝕜 := ℝ) continuous_snd) continuous_const
    refine closure_minimal (s := (M : Set _)) ?_ hcl h
    rintro _ ⟨u,rfl⟩
    change ⟪affineTrace G p,(joint dom D G x hx u).2⟫_ℝ = 0
    rw [joint_apply hk,← pairing dom hc.flux hk hp,← fourDual_moments,
      ((tests_iff dom _).mp u.property).2,map_zero]
  intro hg
  apply (FlowAnalysis.Separation.mem_iff_all_annihilators_vanish M.topologicalClosure
    M.isClosed_topologicalClosure (y,g)).mpr
  intro L hL
  have h₁ (u : tests dom D) : L ((fun i => field u (x i)),K (curl Ω u.val)) = 0 := by
    rw [← joint_apply hk hx]
    exact hL _ (M.le_topologicalClosure ⟨u,rfl⟩)
  have h₂ := point_zero L hk hD hs hne hx hin h₁
  have he (z : ι → Plane) (w : WallL2) : L (z,w) = L (0,w) := by
    rw [show (z,w) = (z,(0:WallL2)) + ((0:ι → Plane),w) by simp [Prod.mk_add_mk],
      map_add,h₂,zero_add]
  obtain ⟨p,hp,hw⟩ := trace_dual L hk dom hD hs hne
    (fun u => (he _ _).symm.trans (h₁ u))
  have hall : (fun f : WallL2 => L (0,f)) = fun f => ⟪affineTrace G p,f⟫_ℝ := by
    apply (hk.dense dom hc).equalizer
      (L.continuous.comp (continuous_const.prodMk continuous_id))
      (continuous_const.inner (𝕜 := ℝ) continuous_id)
    exact funext fun z => (hw z).trans (pairing dom hc.flux hk hp z)
  exact (he y g).trans ((congrFun hall g).trans (hg p hp))

end SingleControl.InteriorBridge.Joint

