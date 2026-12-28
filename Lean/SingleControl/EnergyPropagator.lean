module
public import SingleControl.EnergyBound
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # The energy graph is the graph of a bounded linear propagator -/
@[expose] public noncomputable section
namespace SingleControl.Energy
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution AngularExample Shifts
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 1200000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {kind : Forcing}
  {W : Set (X Ω)} {o : Plane} {v : X Ω}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {j : X Ω →L[ℝ] V} {E : Submodule ℝ V}

variable {Y : Motion Ω} {S s M : ℝ}

theorem dense_energy (dom : Domain Ω Γ) : DenseRange (energy Ω).toLinearMap := by
  have hd := energy_dense dom ⊤ (fun _ _ => Submodule.mem_top)
  exact hd.mono (by rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩)

/-- Extension by continuity from the order-one graph. -/
def propagator (h : Path dom Y S) (hs : s ∈ Icc 0 S) :
    Solenoidal Ω →L[ℝ] Solenoidal Ω :=
  ((energy Ω).comp (evolution h.rich hs)).toLinearMap.extendOfNorm (energy Ω).toLinearMap

theorem agreement (h : Path dom Y S) (hs : s ∈ Icc 0 S) (v : X Ω) :
    propagator h hs (energy Ω v) = energy Ω (evolution h.rich hs v) := by
  obtain ⟨M,hM,hg⟩ := h.gradient_bound
  refine LinearMap.extendOfNorm_eq (f := ((energy Ω).comp (evolution h.rich hs)).toLinearMap)
    (dense_energy dom) ⟨Real.sqrt (Real.exp ((2*M+1)*(S-s))),?_⟩ v
  intro w
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,Real.sq_sqrt (Real.exp_pos _).le]
  exact bound h hs hM hg w

theorem graph_zero (h : Path dom Y S) (hs : s ∈ Icc 0 S) (x y : Solenoidal Ω) :
    (x,y) ∈ Graph (energy Ω) h hs ↔ y = propagator h hs x := by
  constructor
  · intro hxy
    refine closure_minimal (t := {p : Solenoidal Ω × Solenoidal Ω | p.2 = propagator h hs p.1})
      ?_ (isClosed_eq continuous_snd ((propagator h hs).continuous.comp continuous_fst)) hxy
    rintro _ ⟨v,rfl⟩
    exact (agreement h hs v).symm
  · rintro rfl
    have hc : Continuous (fun p => (p,propagator h hs p)) := by fun_prop
    have hi : range (energy Ω).toLinearMap ⊆
        (fun p => (p,propagator h hs p)) ⁻¹' Graph (energy Ω) h hs := by
      rintro _ ⟨v,rfl⟩
      exact subset_closure ⟨v,Prod.ext rfl (agreement h hs v).symm⟩
    exact closure_minimal hi (isClosed_closure.preimage hc) (dense_energy dom x)

end SingleControl.Energy
