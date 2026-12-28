module
public import SingleControl.CalibrationPassage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Strong convergence of moving packet solutions and their terminal curls -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 1400000

variable {Ω Γ : Set Plane} {T t K C M : ℝ} {l : VelocityInterpolation Ω K}
  {B B' : V Ω T →L[ℝ] Load Ω T} {d : Lp ℝ 2 (time T)}

variable {x y : H Ω} {u : V Ω T} {U : ℝ → H Ω} {F : Load Ω T}
  {J : ℝ → X Ω → ℝ}

variable {x' : ℕ → H Ω} {F' : ℕ → Load Ω T} {D : ℕ → V Ω T →L[ℝ] Load Ω T}
  {e : ℕ → Lp ℝ 2 (time T)} {u : ℕ → V Ω T} {U : ℕ → ℝ → H Ω}
  {J : ℕ → ℝ → X Ω → ℝ}

variable {G : Load Ω T} {E : V Ω T →L[ℝ] Load Ω T} {w : V Ω T}

theorem SequenceBounds.comp (b : SequenceBounds u U C M) (φ : ℕ → ℕ) :
    SequenceBounds (u ∘ φ) (U ∘ φ) C M := by
  refine ⟨b.nn,fun n => b.curls (φ n),fun n => b.velocity (φ n),
    fun n => b.agrees (φ n),?_⟩
  intro z
  obtain ⟨R,hR,h⟩ := b.variation z
  exact ⟨R,hR,fun n => h (φ n)⟩

theorem PrefixLimit.comp (a : PrefixLimit u J G E)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    PrefixLimit (u ∘ φ) (J ∘ φ) G E :=
  fun σ hσ w hw => a (φ ∘ σ) (hφ.comp hσ) w hw

theorem SequenceBounds.compact (b : SequenceBounds u U C M)
    (dom : Domain Ω Γ) (m : DirichletModes Ω) (hT : 0 ≤ T) :
    ∃ (φ : ℕ → ℕ) (w : V Ω T), StrictMono φ ∧
      Tendsto (fun n => (val Ω).compLpL 2 (time T) (u (φ n))) atTop
        (𝓝 ((val Ω).compLpL 2 (time T) w)) ∧ WeakGraph (u ∘ φ) w := by
  refine (velocity_compact dom m hT b.nn u U b.curls b.agrees b.velocity
    (fun i => by simpa only [dom.modeJet_val] using b.variation (dom.modeJet m i))).elim ?_
  intro φ hφ
  refine hφ.elim ?_
  intro w hw
  exact ⟨φ,w,hw.1,hw.2.1,hw.2.2.2⟩

theorem identify (dom : Domain Ω Γ) (hT : 0 ≤ T) (hx : x ∈ Solenoidal Ω)
    {G : Load Ω T} {E : V Ω T →L[ℝ] Load Ω T}
    (b : SequenceBounds u U C M)
    (ht : ∀ n, Tested l (x' n) (u n) (U n) (F' n + D n (u n)) (J n))
    (hx' : Tendsto x' atTop (𝓝 x)) (hf : Tendsto F' atTop (𝓝 F))
    (hd : ∀ n, DriftDistance (D n) B (e n)) (he : Tendsto e atTop (𝓝 0))
    (hj : PrefixLimit u J G E) :
    ∃ (φ : ℕ → ℕ) (w : V Ω T), StrictMono φ ∧
      Tendsto (fun n => (val Ω).compLpL 2 (time T) (u (φ n))) atTop
        (𝓝 ((val Ω).compLpL 2 (time T) w)) ∧
      WeakGraph (u ∘ φ) w ∧ Solves l 1 x (B+E) (F+G) w := by
  let m := Classical.choice (dirichlet_modes dom.isOpen dom.bounded)
  refine (b.compact dom m hT).elim ?_
  intro φ hφ
  refine hφ.elim ?_
  intro w hw
  refine ⟨φ,w,hw.1,hw.2.1,hw.2.2,?_⟩
  have hv := hw.2.1
  have hg := hw.2.2
  have hp := hw.1.tendsto_atTop
  have hi := hj φ hp w hg
  exact pass_to_limit dom m hT hx (G := G) (E := E) (D := D ∘ φ) (J := J ∘ φ)
    (u := u ∘ φ) (e := e ∘ φ) (x' := x' ∘ φ) (F' := F' ∘ φ) (B := B) (b.comp φ)
    (fun n => ht (φ n)) (hx'.comp hp) (hf.comp hp) (fun n => hd (φ n))
    (he.comp hp) hg hv hi

theorem velocity_convergence (dom : Domain Ω Γ) (hT : 0 ≤ T) (hx : x ∈ Solenoidal Ω)
    (b : SequenceBounds u U C M)
    (ht : ∀ n, Tested l (x' n) (u n) (U n) (F' n + D n (u n)) (J n))
    (hx' : Tendsto x' atTop (𝓝 x)) (hf : Tendsto F' atTop (𝓝 F))
    (hd : ∀ n, DriftDistance (D n) B (e n)) (he : Tendsto e atTop (𝓝 0))
    (hj : PrefixLimit u J G E) {R : ℝ} (hb : Bounded (B+E) R)
    (hw : Solves l 1 x (B+E) (F+G) w) :
    Tendsto (fun n => (val Ω).compLpL 2 (time T) (u n)) atTop
      (𝓝 ((val Ω).compLpL 2 (time T) w)) := by
  apply by_subsequences
  intro φ hφ
  obtain ⟨σ,v,_,hv,_,hs⟩ := identify dom hT hx (b.comp φ) (D := D ∘ φ)
    (e := e ∘ φ) (fun n => ht (φ n)) (hx'.comp hφ) (hf.comp hφ)
    (fun n => hd (φ n)) (he.comp hφ) (hj.comp hφ)
  rw [unique_graph dom hT hb hs hw] at hv
  exact ⟨σ,hv⟩

end SingleControl.Calibration
