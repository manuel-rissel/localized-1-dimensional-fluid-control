module

public import SingleControl.PulseOrdinaryPrefix
public import SingleControl.ConeEnergy

/-!
# The effective wall input in the velocity formulation

Composition with the curl converts the trace load on L² tests into a
dual energy load in exactly the space used by the velocity equation.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough

variable {T : ℝ}

private theorem pull_load {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (C : E →L[ℝ] W) {F : ℝ → W →L[ℝ] ℝ} (hf : MemLp F 2 (time T)) :
    ∃ G : Lp (E →L[ℝ] ℝ) 2 (time T),
      ∀ᵐ t ∂time T, ∀ z : E, G t z = F t (C z) := by
  let A : (W →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ := ContinuousLinearMap.precomp ℝ C
  have hm := A.comp_memLp' hf
  refine ⟨hm.toLp _,?_⟩
  filter_upwards [hm.coeFn_toLp] with t ht
  intro z
  rw [ht]
  rfl

variable {Ω : Set Plane} {m : ℕ} {x y : ℝ} {d : ListData m}
  {D : Fin m → Scalar Ω →L[ℝ] ℝ}

def Effective (d : ListData m) (D : Fin m → Scalar Ω →L[ℝ] ℝ)
    (x y : ℝ) (G : Load Ω T) : Prop :=
  ∀ᵐ t ∂time T, ∀ z : X Ω, G t z = wallLoad d D x y t (curl Ω z)

theorem effective_exists (hg : ∀ j, Continuous (d.rate j)) :
    ∃ G : Load Ω T, Effective d D x y G :=
  pull_load (curl Ω) (wallLoad_memLp hg)

theorem Effective.integral {G : Load Ω T} (h : Effective d D x y G) (z : X Ω)
    {τ : ℝ} (ht : τ ∈ Icc 0 T) :
    (∫ t in (0:ℝ)..τ, G t z) = ∫ t in Ioc 0 τ, wallLoad d D x y t (curl Ω z) := by
  rw [intervalIntegral.integral_of_le ht.1]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) (h.mono fun _ hh => hh z))

end SingleControl.Pulse.Cartesian
