module

public import Boundary.ForcedEvolution

/-!
# Velocity expansions for finite-energy data

The ambient velocity modes remain orthonormal under the inclusion of the
solenoidal subspace. Completeness on that subspace identifies both the
initial vector series and its energy. Pairing a convergent series with
one mode recovers its coefficient at every time.
-/

@[expose] public section
namespace LocalizedBoundary
open Set Spatial Filter
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane}

theorem Spatial.DirichletModes.ambient_orthonormal (m : DirichletModes Ω) :
    Orthonormal ℝ (fun i => (m.velocity i).val) :=
  m.velocity_orthonormal.comp_linearIsometry (Solenoidal Ω).subtypeₗᵢ

theorem Domain.velocity_series (h : Domain Ω Γ) (m : DirichletModes Ω)
    {x : H Ω} (hx : x ∈ Solenoidal Ω) :
    HasSum (fun i => ⟪(m.velocity i).val,x⟫_ℝ • (m.velocity i).val) x := by
  have hs := h.velocity_converges m ⟨x,hx⟩
  simp only [m.velocityProjection_apply] at hs
  exact hs

theorem Domain.initial_squares (h : Domain Ω Γ) (m : DirichletModes Ω)
    {x : H Ω} (hx : x ∈ Solenoidal Ω) :
    Tendsto (fun s : Finset m.ι => ∑ i ∈ s, (⟪(m.velocity i).val,x⟫_ℝ)^2)
      atTop (𝓝 (‖x‖^2)) := by
  refine ((h.velocity_converges m ⟨x,hx⟩).norm.pow 2).congr ?_
  intro s
  rw [m.velocityProjection_apply,← real_inner_self_eq_norm_sq,
    m.ambient_orthonormal.inner_sum (fun i => ⟪(m.velocity i).val,x⟫_ℝ)]
  simp [sq]

theorem Spatial.DirichletModes.series_pairing (m : DirichletModes Ω)
    {c : m.ι → ℝ} {z : H Ω} (hs : HasSum (fun i => c i • (m.velocity i).val) z)
    (i : m.ι) : ⟪(m.velocity i).val,z⟫_ℝ = c i := by
  let L := innerSL ℝ (m.velocity i).val
  have hp := hs.map L L.continuous
  simp only [L,Function.comp_def,innerSL_apply_apply,real_inner_smul_right] at hp
  refine hp.unique ?_
  have ht := hasSum_single
    (f := fun j => c j * ⟪(m.velocity i).val,(m.velocity j).val⟫_ℝ) i
    (fun j hj => mul_eq_zero_of_right _ (m.ambient_orthonormal.inner_eq_zero hj.symm))
  rwa [real_inner_self_eq_norm_sq,m.ambient_orthonormal.norm_eq_one,one_pow,mul_one] at ht

end LocalizedBoundary
