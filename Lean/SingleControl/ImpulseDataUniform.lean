module
public import SingleControl.ImpulseDataPhysical

/-! # Derivation of the uniform drift bound and strong convergence -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseData
open SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Cone.Rough
open SingleControl.AppendixWall (Correction)

variable {A E Γ : Set Plane} {B J K T γ δ : ℝ} {f : Frame J}
  {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : ℕ → Load (interior A) T}
  {P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}
  {Z : Correction J T} {η : Type} [Fintype η]
  {b : ℝ} {x : H (interior A)}
  {g : Lp (H (interior A)) 2 (time T)}
  {r : ∀ n, Raw dom Y V₀ T γ (h n) B (p n) l (G n) (P n)}

variable {tube : Tube f A E δ}
  {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {J₀ : E₀ →ₗ[ℝ] H (interior A)} {z : Lp E₀ 2 (time T)} {d₀ : Correction J T}

variable {Y₀ : E₀} {a₀ : Lp ℝ 2 (time T)}

variable (a : Physical tube r η b x J₀ Y₀ a₀ z g d₀ Z)

def Physical.coord (a : Physical tube r η b x J₀ Y₀ a₀ z g d₀ Z) (n : ℕ) :=
  combined Y₀ (a.signal n) (a.velocity n)

include a
omit [FiniteDimensional ℝ E₀]

theorem Physical.coord_ae (n : ℕ) :
    ∀ᵐ t ∂time T, a.coord n t = (r n).a t • Y₀ +
      drift (a.cell n) (r n).σ Y₀ a.e (a.weight n) t := by
  filter_upwards [combined_ae Y₀ (a.signal n) (a.velocity n),a.sample n,a.first n]
    with t ht hs he
  exact ht.trans (by rw [hs,he])

theorem Physical.strong_coord :
    Tendsto a.coord atTop (𝓝 (combined Y₀ a₀ z)) :=
  ((((ContinuousLinearMap.toSpanSingleton ℝ Y₀).compLpL 2
    (time T)).continuous.tendsto _).comp a.amplitude).add a.strong

theorem Physical.uniform (n : ℕ) :
    ∀ᵐ t ∂time T, ‖a.coord n t‖ ≤ ImpulseData.cap m B a.cap Y₀ a.e := by
  filter_upwards [a.coord_ae n,ae_restrict_mem measurableSet_Icc] with t ht hs
  rw [ht]
  exact drift_bound (r n) (a.cell n) a.nonneg (a.bound n) Y₀ a.e hs

end SingleControl.ImpulseData
