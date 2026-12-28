module
public import SingleControl.VariableTotal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Weak time derivatives with values in the dual Dirichlet space -/
@[expose] public noncomputable section
namespace Planar.FreeControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {κ μ ν T t : ℝ} {F G : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {z y : ℝ → Scalar Ω} {W V : ℝ → H Ω} {z₀ y₀ : Scalar Ω} {M K : ℝ}
  {L P : ℝ → Scalar Ω →L[ℝ] H Ω}

variable {ι : Type*} {l : Filter ι} {L' : ι → ℝ → Scalar Ω →L[ℝ] H Ω}
  {F' W' : ι → ℝ → H Ω} {z' : ι → ℝ → Scalar Ω} {z₀' : ι → Scalar Ω} {ν' : ι → ℝ}
open SingleControl.EndpointRank

/-- The graph model of H¹₀ with the maximum of the two L² norms. -/
def zeroTraceSpace (Ω : Set Plane) : Submodule ℝ (Scalar Ω × H Ω) where
  carrier := {x | DirichletGraph x.1 x.2}
  zero_mem' := by
    refine ⟨fun _ => 0, tendsto_const_nhds, ?_⟩
    simp only [map_zero]
    exact tendsto_const_nhds
  add_mem' := by
    rintro x y ⟨p,hp,hp'⟩ ⟨q,hq,hq'⟩
    refine ⟨fun i => p i + q i, hp.add hq, ?_⟩
    simp only [map_add]
    exact hp'.add hq'
  smul_mem' := by
    rintro a x ⟨p,hp,hp'⟩
    refine ⟨fun i => a • p i, hp.const_smul a, ?_⟩
    simp only [map_smul]
    exact hp'.const_smul a

abbrev negativeSpace (Ω : Set Plane) := (zeroTraceSpace Ω) →L[ℝ] ℝ

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pullFlux (A : E →L[ℝ] H Ω) : H Ω →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ A).comp (innerSLFlip ℝ (E := H Ω))

theorem pull_mem (hf : MemLp F 2 τ) (A : E →L[ℝ] H Ω) :
    MemLp (fun s => pullFlux A (F s)) 2 τ :=
  (pullFlux A).comp_memLp' hf

theorem pull_limit (h : L2limit T l F' F) (hf : MemLp F 2 τ)
    (hf' : ∀ i, MemLp (F' i) 2 τ) (A : E →L[ℝ] H Ω) :
    L2limit T l (fun i t => pullFlux A (F' i t)) (fun s => pullFlux A (F s)) :=
  h.map hf hf' (pullFlux A)

end

def dirichletGradient (Ω : Set Plane) : zeroTraceSpace Ω →L[ℝ] H Ω :=
  (ContinuousLinearMap.snd ℝ (Scalar Ω) (H Ω)).comp (zeroTraceSpace Ω).subtypeL

def HasTimeDerivative (T : ℝ) (z : ℝ → Scalar Ω) (u : ℝ → negativeSpace Ω) : Prop :=
  MemLp u 2 (volume.restrict (Icc (0:ℝ) T)) ∧
    ∀ a : zeroTraceSpace Ω, ∀ t ∈ Icc 0 T,
      ⟪a.val.1,z t - z 0⟫_ℝ = ∫ s in (0:ℝ)..t, u s a

theorem time_derivative (h : WeakFlux T z F) (hf : MemLp F 2 τ) :
    HasTimeDerivative T z (fun s => pullFlux (dirichletGradient Ω) (F s)) := by
  refine ⟨pull_mem hf (dirichletGradient Ω), ?_⟩
  intro a t ht
  have hi : IntervalIntegrable F volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (f := F) ht.1 (enorm_ne_top (x := F 0))).mpr
    exact IntegrableOn.mono_set (hf.integrable (by norm_num)) (Icc_subset_Icc_right ht.2)
  rw [h.graph (show DirichletGraph a.val.1 a.val.2 from a.property) ht]
  exact ((innerSL ℝ a.val.2).intervalIntegral_comp_comm hi).symm

end Planar.FreeControl

