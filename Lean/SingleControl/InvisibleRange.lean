module
public import SingleControl.InvisibleBlocks
public import SingleControl.InvisiblePulses

/-! # Exact span of terminal observations for the linearized controls -/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}

open EndpointRank
variable {a : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (m : DirichletModes Ω)

def images (A : Scalar Ω →L[ℝ] E) (z : Scalar Ω) : Submodule ℝ E :=
  Submodule.span ℝ ((fun r => A (block m r z)) '' range m.l)

/-- A single translated family of derivatives of compactly supported
bumps suffices, even with the integral constraint. -/
theorem range_eq (hν : 0 < ν) (hat : a < T) (A : Scalar Ω →L[ℝ] E)
    (D : space a T true →L[ℝ] Scalar Ω) (z : Scalar Ω)
    (hd : ∀ (u : space a T true) i,
      ⟪m.e i,D u⟫_ℝ = gain ν T (m.l i) u.val * ⟪m.e i,z⟫_ℝ) :
    LinearMap.range (A.comp D).toLinearMap = images m A z := by
  have he (u : space a T true) :=
    block_factor m (g := fun r => gain ν T r u.val) (hd u)
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    change A (D u) ∈ (images m A z : Set E)
    refine (images m A z).closed_of_finiteDimensional.mem_of_tendsto
      ((block_sum m (D u)).mapL A) (Eventually.of_forall fun s => ?_)
    refine Submodule.sum_mem _ (fun r _ => ?_)
    by_cases hz : block m r (D u) = 0
    · simp [hz]
    have hr := block_ne m hz
    rw [he,map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r,hr,rfl⟩)
  · let K := LinearMap.range (A.comp D).toLinearMap
    apply Submodule.span_le.mpr
    rintro _ ⟨r,hr,rfl⟩
    change A (block m r z) ∈ K
    rw [← K.orthogonal_orthogonal]
    apply (Kᗮ.mem_orthogonal _).mpr
    intro w hw
    let ℓ := (innerSL ℝ w).comp A
    have hw' (u : space a T true) : ℓ (D u) = 0 := (K.mem_orthogonal' w).mp hw _ ⟨u,rfl⟩
    obtain ⟨u,hu,δ,hδ,hv⟩ := pulses hν hat
    have ht : ∀ t ∈ Ioo 0 δ, ∃ y : Scalar Ω, ℓ y = 0 ∧
        ∀ i, ⟪m.e i,y⟫_ℝ = Real.exp (-ν*m.l i*t) * ⟪m.e i,D u⟫_ℝ := by
      intro t h
      obtain ⟨v,hv⟩ := hv t h
      exact ⟨D v,hw' _,fun i => by rw [hd,hd,hv,mul_assoc]⟩
    have hb := isolate m hν ℓ hδ ht r
    rw [he,map_smul,smul_eq_mul] at hb
    obtain ⟨i,rfl⟩ := hr
    exact (mul_eq_zero.mp hb).resolve_left (hu _ (m.pos i))

end SingleControl.Invisible
