module
public import SingleControl.PulseCoordinatesFields

/-! # Strong convergence in the drift span and in ambient space -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseData.Coordinates
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough (time)
open scoped Topology

variable {Ω : Set Plane} {T : ℝ}

/-- Inclusion into ambient space on each time slice preserves the time L² norm. -/
def paths (S : Submodule ℝ (H Ω)) (T : ℝ) :
    Lp S 2 (time T) →ₗᵢ[ℝ] Lp (H Ω) 2 (time T) where
  toLinearMap := (S.subtypeL.compLpL 2 (time T)).toLinearMap
  norm_map' u := by
    change ‖S.subtypeL.compLpL 2 (time T) u‖ = ‖u‖
    have he : ∀ᵐ t ∂time T, ‖S.subtypeL.compLpL 2 (time T) u t‖ = ‖u t‖ := by
      filter_upwards [S.subtypeL.coeFn_compLpL u] with t ht
      rw [ht]
      rfl
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.le))
      (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.ge))

variable {S : Submodule ℝ (H Ω)}

theorem paths_ae (u : Lp S 2 (time T)) :
    ∀ᵐ t ∂time T, paths S T u t = S.subtype (u t) :=
  S.subtypeL.coeFn_compLpL u

theorem strong_iff {v : ℕ → Lp S 2 (time T)} {z : Lp S 2 (time T)} :
    Tendsto v atTop (𝓝 z) ↔ Tendsto (fun n => paths S T (v n)) atTop (𝓝 (paths S T z)) :=
  (paths S T).isometry.tendsto_nhds_iff

/-- An ambient limit of paths valued in the fixed finite-dimensional
subspace automatically has a representative in that subspace. -/
theorem lift_limit [FiniteDimensional ℝ S] {v : ℕ → Lp S 2 (time T)}
    {z : Lp (H Ω) 2 (time T)}
    (h : Tendsto (fun n => paths S T (v n)) atTop (𝓝 z)) :
    ∃ u : Lp S 2 (time T), paths S T u = z ∧ Tendsto v atTop (𝓝 u) := by
  let _ := FiniteDimensional.complete ℝ S
  have hz := (paths S T).isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto h
    (Eventually.of_forall fun n => mem_range_self (v n))
  obtain ⟨u,rfl⟩ := hz
  exact ⟨u,rfl,strong_iff.mpr h⟩

theorem combined_paths (Y : S) (a : Lp ℝ 2 (time T)) (z : Lp S 2 (time T)) :
    paths S T (combined Y a z) = combined (S.subtype Y) a (paths S T z) := by
  apply Lp.ext
  filter_upwards [paths_ae (combined Y a z),combined_ae Y a z,
    combined_ae (S.subtype Y) a (paths S T z),paths_ae z] with t ht ha hb hz
  rw [ht,ha,map_add,map_smul,hb,hz]

end SingleControl.ImpulseData.Coordinates
