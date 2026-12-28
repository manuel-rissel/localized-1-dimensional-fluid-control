module
public import SingleControl.ImpulseDataSequence

/-! # Strong terminal convergence for finite-dimensional drift and physical loads -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseData
open SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Cone.Rough
open SingleControl.Calibration (Cut Grid derivative integrated signedSamples fresh shifted)
variable {A E Γ Ω : Set Plane} {B C D J K L N R T t γ δ β : ℝ} {f : Frame J}
  {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : ℕ → Load (interior A) T}
  {P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}
  {q : ∀ n, Cut dom T T γ (h n) β C (p n) l (G n) (P n)}

open SingleControl.AppendixWall (Correction correction correction_ae WeakLoad)
open SingleControl.Calibration (Wall wallLoad wallLoad_test)
variable {Z : Correction J T} {Z' : ℕ → Correction J T}
   {c : ∀ n, Cells T (h n) (p n)} {d : ∀ n, κ n → Wall J}

variable {η : Type} [Fintype η] {M : Fields (interior A) η}
    {U : Scalar (interior A) →L[ℝ] H (interior A)}
    {w : ∀ n, η → κ n × Fin m → ℝ}
    {H₁ H₂ : ℕ → ℝ → Scalar (interior A) →L[ℝ] H (interior A)}
    {P' : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}
variable {b W : ℝ} {F : Load (interior A) T}
    {x : H (interior A)} {v : V (interior A) T →L[ℝ] Load (interior A) T}
    {g : Lp (H (interior A)) 2 (time T)}
    {g' : ℕ → Lp (H (interior A)) 2 (time T)} {e : ℕ → Lp ℝ 2 (time T)}
variable {r : ∀ n, Raw dom Y V₀ T γ (h n) B (p n) l (G n) (P n)}
    {Z₀ : ℝ → H (interior A)}

variable {tube : Tube f A E δ}
  {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {J₀ : E₀ →ₗ[ℝ] H (interior A)} {z : Lp E₀ 2 (time T)} {d₀ : Correction J T}


theorem load_add (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (g : Lp (H (interior A)) 2 (time T)) (d₀ Z : Correction J T) :
    load tube dom g (d₀ + Z) = load tube dom g d₀ + correction tube dom T Z :=
  (congrArg (Cone.Rough.body (interior A) T g + ·)
    (map_add (correction tube dom T) d₀ Z)).trans (add_assoc _ _ _).symm

/-- The wall datum in the limiting path is the sum of the strong background
trace and the weak packet limit. The velocity in the drift includes both
the normal background and the accumulated displacements. -/
theorem pulse_limit (a : Data tube r η b x J₀ z g d₀ Z)
    (hY : ContDiff ℝ ∞ Y) (hB : 0 < B) (hγ : γ ∈ Ioc (0:ℝ) 1)
    (hb : 0 < b) (hT : b < T) (hs : ∀ n i, ((a.cell n).J i).stop ≤ b) :
    ∃ H₀ v, Multiplies T (flow J₀ z) H₀ ∧ Transported v H₀ ∧
      Convergence l x (load tube dom g (d₀ + Z)) v (fun n => (r n).U T) := by
  refine (a.sequence hb.le).elim fun W hw => hw.2.2.elim fun s hc => ?_
  refine Eq.mpr (congrArg (fun Q => ∃ H₀ v, Multiplies T (flow J₀ z) H₀ ∧
    Transported v H₀ ∧ Convergence l x Q v (fun n => (r n).U T))
    (load_add tube dom g d₀ Z)) ?_
  exact pulse_convergence s tube hY hB hγ hb hT (by rw [hc]; exact hs) hw.1 hw.2.1

end SingleControl.ImpulseData

