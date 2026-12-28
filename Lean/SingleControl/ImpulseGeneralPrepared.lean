module
public import SingleControl.ImpulseGeneralAccumulation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Strong terminal convergence on a prepared sequence -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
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


/-- The terminal state is represented in the strong graph space. -/
def Terminal (l : VelocityInterpolation Ω K) (x : H Ω) (D : Load Ω T)
    (v : V Ω T →L[ℝ] Load Ω T) (y : ℕ → H Ω) : Prop :=
  ∃ w V₁ z, Path l 1 x w (D + v w) V₁ ∧ val Ω z = V₁ T ∧
    (∀ n, val Ω (strongValue Ω (y n)) = y n) ∧
    Tendsto (fun n => strongValue Ω (y n)) atTop (𝓝 z)

theorem prepared_terminal (tube : Tube f A E δ) (hl : 0 ≤ L)
    (a : ∀ n, Prepared (q n) D L N) (c : ∀ n, Cells T (h n) (p n))
    (hh : Tendsto h atTop (𝓝 0))
    (hs : ∀ n, StepWall (c n) (d n) (Z' n))
    (hi : Incoming f A h d (fun n => (q n).incoming))
    (hw : ∀ H : Correction J T →L[ℝ] ℝ,
      Tendsto (fun n => H (Z' n)) atTop (𝓝 (H Z)))
    (hd : Displaced q M w R)
    (hU : ∀ n u, ⇑(U u) =ᵐ[volume.restrict (interior A)] fun x => u x • (q n).V x)
    (hp : ∀ n, Transported (P n) (H₁ n)) (hp' : ∀ n, Transported (P' n) (H₂ n))
    (he : ∀ n, ∀ᵐ r ∂time T, H₂ n r = H₁ n r + (c n).effective (q n).σ U M (w n) r)
    (hx : Tendsto (fun n => (q n).U 0) atTop (𝓝 x))
    (hdist : ∀ n, DriftDistance (P' n) v (e n)) (hd₀ : Tendsto e atTop (𝓝 0))
    (hF : WeakLoad G F) (htan : x ∈ Solenoidal (interior A))
    (hb : 0 < b) (hT : b < T) (hB : Bounded v W)
    (hg : Tendsto g' atTop (𝓝 g))
    (h₁ : ∀ n, BodyOnly b (G n) (g' n))
    (h₂ : ∀ u, BodyOnly b (F + correction tube dom T Z + v u) g)
    (hend : ∀ n i, (p n i).stop ≤ b)
    (hz : ∀ n, ∀ᵐ r ∂volume.restrict (Icc b T), P n (q n).jet r = 0) :
    Terminal l x (F + correction tube dom T Z) v (fun n => (q n).U T) := by
  let modes := Classical.choice (dirichlet_modes dom.isOpen dom.bounded)
  have ha := impulse modes a hl
  have hm := moments tube modes a c hh hs hi hw hd hU hp hp' he
  have hD : WeakLoad (fun _ => correction tube dom T Z) (correction tube dom T Z) :=
    fun _ => tendsto_const_nhds
  have hj (n) (t) (ht : t ∈ Icc b T) : (a n).changes t = (a n).changes b :=
    (a n).late hb.le (hend n) (hz n) ht
  have hu : Terminal l x (F + correction tube dom T Z) v (fun n => (a n).grid.U T) :=
    AppendixWall.impulse_limit ha hm hx hD hdist hd₀ hF htan hb hT hB hg h₁ h₂ hj
  exact (congrArg (Terminal l x (F + correction tube dom T Z) v)
    (funext (fun n => (a n).terminal))).mp hu

end SingleControl.ImpulseGeneral
