module
public import SingleControl.ImpulseGeneralLimit
public import SingleControl.ImpulseGeneralFree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Pulse convergence from the physical jump law and cell moments -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Cone.Rough
open SingleControl.Calibration (Cut Grid derivative integrated signedSamples fresh shifted)
variable {A E Γ : Set Plane} {B J K T γ δ : ℝ} {f : Frame J}
  {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : ℕ → Load (interior A) T}
  {P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}

open SingleControl.AppendixWall (Correction correction correction_ae WeakLoad)
open SingleControl.Calibration (Wall wallLoad wallLoad_test)
variable {Z : Correction J T}
variable {η : Type} [Fintype η]
variable {b W : ℝ} {F : Load (interior A) T}
  {x : H (interior A)} {g : Lp (H (interior A)) 2 (time T)}
variable {r : ∀ n, Raw dom Y V₀ T γ (h n) B (p n) l (G n) (P n)}
  {Z₀ : ℝ → H (interior A)}

theorem Sequence.tangent (a : Sequence f r η b x F Z Z₀ g)
    (hT : 0 ≤ T) : x ∈ Solenoidal (interior A) :=
  (isClosed_solenoidal (interior A)).mem_of_tendsto a.start
    (Eventually.of_forall fun n => (r n).law.tangent _ (left_mem_Icc.mpr hT))

/-- Pulse convergence, including the generated drift and arbitrary weakly
converging arclength traces. No approximation estimates for the solutions
are assumed. The limit velocity field is given as an essentially bounded
representative of the strong finite-dimensional limit. -/
theorem pulse_convergence (a : Sequence f r η b x F Z Z₀ g)
    (tube : Tube f A E δ) (hY : ContDiff ℝ ∞ Y)
    (hB : 0 < B) (hγ : γ ∈ Ioc (0:ℝ) 1)
    (hb : 0 < b) (hT : b < T) (hs : ∀ n i, ((a.cell n).J i).stop ≤ b)
    (hW : 0 ≤ W) (hz : Velocity T W Z₀) :
    ∃ H₀ v, Multiplies T Z₀ H₀ ∧ Transported v H₀ ∧
      Convergence l x (F + correction tube dom T Z) v (fun n => (r n).U T) := by
  refine (hz.transport hW dom.isOpen).elim fun H₀ h =>
    h.elim fun v he => ⟨H₀,v,he.1,he.2.1,?_⟩
  exact a.converges tube hY hB hγ (a.tangent (hb.trans hT).le) hb hT
    he.2.1 he.1 he.2.2 (a.final_body tube hb.le hs he.2.1 he.1)

end SingleControl.ImpulseGeneral
