module
public import Boundary.ModeBounds
public import Boundary.ModeEquation

/-!
# Construction and compactness of forced Galerkin trajectories

Each finite-dimensional problem starts at the orthogonal projection of
the same datum and uses the same prescribed force. The estimates are
written in the physical norms and do not depend on the selected modes.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter Free ModeSystem
open scoped Topology

variable {Ω Γ : Set Plane} {K ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

def ForcedApproximation (h : Domain Ω Γ) (m : DirichletModes Ω)
    (l : VelocityInterpolation Ω K) (ν : ℝ) (x : H Ω) (F : Lp (H Ω) 2 τ)
    (s : ℕ → Finset m.ι) (u : ℕ → Lp (X Ω) 2 τ) : Prop :=
  (∀ n, ∃ (A : ModeSystem h m l ν (s n))
      (p : (A.system.projected A.j x F).EnergySolution T),
        ⇑(u n) =ᵐ[τ] fun t => A.jet (p.u t)) ∧
  (∀ n, ‖(curl Ω).compLpL 2 τ (u n)‖ ≤
    √((‖x‖^2/2 + loadNorm F * (‖x‖ + 2 * loadNorm F))/ν)) ∧
  ∃ he : ∀ n, ∀ᵐ t ∂τ, ‖val Ω (u n t)‖ ≤ ‖x‖ + 2 * loadNorm F,
    h.GalerkinMomentum m l ν s x F u he

def StrongVelocityLimit (Ω : Set Plane) (u : ℕ → Lp (X Ω) 2 τ) : Prop :=
  ∃ (σ : ℕ → ℕ) (v : Lp (H Ω) 2 τ), StrictMono σ ∧
    Tendsto (fun n => (val Ω).compLpL 2 τ (u (σ n))) atTop (𝓝 v) ∧
    ∀ (φ : Plane → Vec) (χ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      Continuous χ → HasCompactSupport χ → ∀ i : Fin 2,
      let q := fun x => fderiv ℝ φ x (axis i)
      Tendsto (fun n => ∫ t, advective i q χ ((val Ω).compLpL 2 τ (u (σ n))) t ∂τ)
        atTop (𝓝 (∫ t, advective i q χ v t ∂τ))

set_option maxHeartbeats 1600000 in
theorem Domain.forced_sequence (h : Domain Ω Γ) (m : DirichletModes Ω)
    (l : VelocityInterpolation Ω K) (hT : 0 ≤ T) (hν : 0 < ν) (x : H Ω)
    (F : Lp (H Ω) 2 τ) (s : ℕ → Finset m.ι)
    (hs : ∀ n, Nonempty (ModeSystem h m l ν (s n))) :
    ∃ u, ForcedApproximation h m l ν x F s u ∧ StrongVelocityLimit Ω u := by
  let A := fun n => Classical.choice (hs n)
  choose p u hu he hb using fun n => (A n).trajectory x F hT hν
  have hm : h.GalerkinMomentum m l ν s x F u he :=
    fun n => (A n).integrated x F (p n) (u n) (hu n) (he n)
  have hE : 0 ≤ ‖x‖ + 2 * loadNorm F := by
    have := loadNorm_nonneg F hT
    positivity
  exact ⟨u,⟨fun n => ⟨A n,p n,hu n⟩,hb,he,hm⟩,
    h.galerkin_momentum_limit m l ν hT hE s x F u he hb hm⟩

end LocalizedBoundary
