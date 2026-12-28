module
public import SingleControl.ImpulseGeneralEquation
public import SingleControl.ImpulseGeneralEffective
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The cumulative impulse law for arbitrary cells -/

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


private theorem mode_variation {Ω : Set Plane} {dom : Domain Ω Γ}
    {u : ℝ → H Ω} {D N T : ℝ}
    (modes : DirichletModes Ω) (i : modes.ι)
    (hv : ∀ w : Scalar Ω, Variation T (Grid.cost dom D N w) (fun t => ⟪u t,recover dom w⟫_ℝ)) :
    Variation T (Grid.cost dom D N (curl Ω (dom.modeJet modes i)))
      (fun t => ⟪u t,(modes.velocity i).val⟫_ℝ) := by
  have he : recover dom (curl Ω (dom.modeJet modes i)) = (modes.velocity i).val := by
    change val Ω (reconstruction dom.curl_bijective (curl Ω (dom.modeJet modes i))) = _
    rw [reconstruction_curl]
    exact dom.modeJet_val modes i
  have hu := hv (curl Ω (dom.modeJet modes i))
  rw [he] at hu
  exact hu

theorem impulse (modes : DirichletModes (interior A))
    (a : ∀ n, Prepared (q n) D L N) (hl : 0 ≤ L) :
    AppendixWall.Impulse modes l L L (fun n => (q n).jet) (fun n => (a n).grid.U)
      (fun n => (q n).U 0) G (fun n => (a n).changes) := by
  refine ⟨hl,fun n => (a n).grid.agrees,fun n => (a n).grid.tangent,
    fun n => (a n).uniform.energy,fun n => (a n).uniform.curl,?_,
    fun n _ ht => (a n).equation ht⟩
  intro i
  let z := curl (interior A) (dom.modeJet modes i)
  exact ⟨Grid.cost dom D N z,Grid.cost_nonneg dom (a 0).grid.nn
    (a 0).uniform.weights.factor z,fun n => mode_variation modes i (a n).uniform.variation⟩

private theorem combine {a b d e u v r x x' y w : ℝ} (h : a-b = u+v)
    (k : d = e+r-x'-y) (hk : x' = x) :
    (e-w+(r+v))-(x-u)-y = a+d-(w+b) := by
  rw [k,hk,show a = u+v+b from sub_eq_iff_eq_add.mp h]
  abel

private theorem sum_limit {a b c d f : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0))
    (he : ∀ n, a n + b n - c n - d n = f n) :
    Tendsto f atTop (𝓝 0) := by
  have hh := (((ha.add hb).sub hc).sub hd)
  simp only [zero_add,sub_zero] at hh
  exact hh.congr' (Eventually.of_forall he)

theorem moments (tube : Tube f A E δ) (modes : DirichletModes (interior A))
    (a : ∀ n, Prepared (q n) D L N) (c : ∀ n, Cells T (h n) (p n))
    (hh : Tendsto h atTop (𝓝 0))
    (hs : ∀ n, StepWall (c n) (d n) (Z' n))
    (hi : Incoming f A h d (fun n => (q n).incoming))
    (hw : ∀ H : Correction J T →L[ℝ] ℝ,
      Tendsto (fun n => H (Z' n)) atTop (𝓝 (H Z)))
    (hd : Displaced q M w R)
    (hU : ∀ n u, ⇑(U u) =ᵐ[volume.restrict (interior A)] fun x => u x • (q n).V x)
    (hp : ∀ n, Transported (P n) (H₁ n)) (hp' : ∀ n, Transported (P' n) (H₂ n))
    (he : ∀ n, ∀ᵐ r ∂time T, H₂ n r = H₁ n r + (c n).effective (q n).σ U M (w n) r) :
    AppendixWall.Moments dom modes (fun n => (q n).jet) (fun n => (a n).changes)
      (fun _ => correction tube dom T Z) P' := by
  intro i t ht
  let z := dom.modeJet modes i
  have ht₁ := incoming_limit tube a c hs hi hw hh ht z
  have ht₂ := shift_averaged tube a c hh hd ht (curl (interior A) z)
  have ht₃ := drift_average a c hh ht (derivative dom U (curl (interior A) z))
  have ht₄ := Calibration.extra_limit q hh (a 0).width (fun n => (a n).control)
    (fun n => (a n).uniform.weights) t z
  refine sum_limit ht₁ ht₂ ht₃ ht₄ (fun n => ?_)
  have hk := Cut.impulse (a n).control (a n).width (a n).small t z
  have hd' := (q n).test_drift (hU n) t z
  exact combine (effective_average dom (hp n) (hp' n) (he n) (q n).jet z ht)
    hk hd'

end SingleControl.ImpulseGeneral
