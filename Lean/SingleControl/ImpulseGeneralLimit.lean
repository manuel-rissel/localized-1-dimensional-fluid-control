module
public import SingleControl.ImpulseGeneralReady
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Terminal graph-norm convergence from the raw pulse data -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Cone.Rough
open SingleControl.Calibration (Cut Grid derivative integrated signedSamples fresh shifted)
open SingleControl.AppendixWall (Correction correction correction_ae WeakLoad)
open SingleControl.Calibration (Wall wallLoad wallLoad_test)

section
variable {Ω : Set Plane} {K T : ℝ}

/-- Terminal convergence as h tends to zero. The velocity equality holds for all
sufficiently fine meshes, including at T itself. -/
def Convergence (l : VelocityInterpolation Ω K) (x : H Ω) (D : Load Ω T)
    (v : V Ω T →L[ℝ] Load Ω T) (y : ℕ → H Ω) : Prop :=
  ∃ w V₁ z, Path l 1 x w (D + v w) V₁ ∧ val Ω z = V₁ T ∧
    (∀ᶠ n in atTop, val Ω (strongValue Ω (y n)) = y n) ∧
    Tendsto (fun n => strongValue Ω (y n)) atTop (𝓝 z)

theorem Terminal.of_tail {y : ℕ → H Ω} {l : VelocityInterpolation Ω K}
    {x : H Ω} {D : Load Ω T} {v : V Ω T →L[ℝ] Load Ω T} {k : ℕ}
    (a : Terminal l x D v (fun n => y (n+k))) :
    Convergence l x D v y := by
  obtain ⟨w,V₁,z,hp,hz,hy,ht⟩ := a
  refine ⟨w,V₁,z,hp,hz,?_,(tendsto_add_atTop_iff_nat
    (f := fun n => strongValue Ω (y n)) k).mp ht⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  simpa only [Nat.sub_add_cancel hn] using hy (n-k)

end

variable {A E Γ : Set Plane} {B J K T γ δ : ℝ} {f : Frame J}
  {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : ℕ → Load (interior A) T}
  {P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}
variable {Z : Correction J T}
variable {η : Type} [Fintype η]
variable {b W : ℝ} {F : Load (interior A) T}
    {x : H (interior A)} {v : V (interior A) T →L[ℝ] Load (interior A) T}
    {g : Lp (H (interior A)) 2 (time T)}
variable {r : ∀ n, Raw dom Y V₀ T γ (h n) B (p n) l (G n) (P n)}
    {Z₀ : ℝ → H (interior A)}
variable {H₀ : ℝ → Scalar (interior A) →L[ℝ] H (interior A)}

theorem Sequence.converges (a : Sequence f r η b x F Z Z₀ g)
    (tube : Tube f A E δ) (hY : ContDiff ℝ ∞ Y)
    (hB : 0 < B) (hγ : γ ∈ Ioc (0:ℝ) 1)
    (htan : x ∈ Solenoidal (interior A)) (hb : 0 < b) (hT : b < T)
    (hv : Transported v H₀) (hy : Multiplies T Z₀ H₀) (hw : Bounded v W)
    (h₂ : ∀ u, BodyOnly b (F + correction tube dom T Z + v u) g) :
    Convergence l x (F + correction tube dom T Z) v (fun n => (r n).U T) := by
  refine (a.prepared_tail tube hY hB (hb.trans hT).le hγ).elim fun β hc =>
    hc.elim fun C hd => hd.elim fun D hl => hl.elim fun L hn =>
    hn.elim fun N hk => hk.elim fun k he => ?_
  let y n := Classical.choice (he.2 n)
  let q := a.reindex (tendsto_add_atTop_nat k)
  exact Terminal.of_tail (k := k)
    (q.ready_terminal tube y he.1 htan hb hT hv hy hw h₂)

end SingleControl.ImpulseGeneral
