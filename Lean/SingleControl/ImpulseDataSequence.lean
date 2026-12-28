module
public import SingleControl.ImpulseDataInput

/-! # Recover the auxiliary strong convergence data from the physical inputs -/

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


theorem Data.sequence (a : Data tube r η b x J₀ z g d₀ Z) (hb : 0 ≤ b) :
    ∃ W, 0 ≤ W ∧ Velocity T W (flow J₀ z) ∧
      ∃ s : Sequence f r η b x (load tube dom g d₀) Z (flow J₀ z) g, s.cell = a.cell := by
  obtain ⟨M,hM,h⟩ := finite_bound dom a.regular
  obtain ⟨d,hd,he⟩ := h.distance a.strong
  refine ⟨M * a.size,mul_nonneg hM a.positive,h.velocity hM (limit_bound a.strong a.uniform),
    ⟨a.scale,a.cell,a.fields,a.weight,a.cap,a.nonneg,a.bound,a.shift,a.wall,a.trace,
      a.step,a.packet,a.weak,a.U,a.acts,fun n => flow J₀ (a.coord n),a.total,
      fun n => ⟨_,h.velocity hM (a.uniform n)⟩,d,he,hd,a.start,?_,a.force,a.forcing,?_,
      a.off,a.last⟩,rfl⟩
  · exact (load_limit tube dom a.forcing a.approx).congr (fun n => (a.equation n).symm)
  intro n
  rw [a.equation n]
  exact load_free tube dom hb (a.quiet n)

end SingleControl.ImpulseData

