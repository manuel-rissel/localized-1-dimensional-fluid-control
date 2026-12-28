module
public import SingleControl.AppendixWallImpulseMoments
public import SingleControl.AppendixWallImpulseData
public import SingleControl.ConeSolve

/-! # Identification of the limiting equation for the impulsive balances -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough

variable {Ω Γ : Set Plane} {K T C M N b : ℝ}
  {dom : Domain Ω Γ} {m : DirichletModes Ω} {l : VelocityInterpolation Ω K}
  {u : ℕ → V Ω T} {U : ℕ → ℝ → H Ω} {w : V Ω T}
  {x' : ℕ → H Ω} {x : H Ω} {J : ℕ → ℝ → X Ω → ℝ}
  {F' D' : ℕ → Load Ω T} {F D : Load Ω T}
  {B' : ℕ → V Ω T →L[ℝ] Load Ω T} {B : V Ω T →L[ℝ] Load Ω T}
  {d : ℕ → Lp ℝ 2 (time T)}
  {f' : ℕ → Lp (H Ω) 2 (time T)} {f : Lp (H Ω) 2 (time T)}

theorem Impulse.identify (a : Impulse m l C M u U x' F' J)
    (h : Moments dom m u J D' B')
    (hx : Tendsto x' atTop (𝓝 x)) (hD : WeakLoad D' D)
    (ha : ∀ n, DriftDistance (B' n) B (d n)) (hd : Tendsto d atTop (𝓝 0))
    (hF : WeakLoad F' F) (htan : x ∈ Solenoidal Ω)
    (hT : 0 ≤ T) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hv : Tendsto (fun n => (val Ω).compLpL 2 (time T) (u (φ n))) atTop
      (𝓝 ((val Ω).compLpL 2 (time T) w)))
    (hg : ∀ L : V Ω T →L[ℝ] ℝ, Tendsto (fun n => L (u (φ n))) atTop (𝓝 (L w))) :
    Solves l 1 x B (F + D) w := by
  unfold Solves
  rw [add_assoc]
  exact passage dom m l 1 hT htan (u ∘ φ) w (F' ∘ φ) F (D+B w)
    (fun n => a.essential (φ n)) (fun n => a.curlBound (φ n)) hv hg
    (fun L => (hF L).comp hφ)
    (fun n i t => ⟪(m.velocity i).val,x' (φ n) - x⟫_ℝ + J (φ n) t (dom.modeJet m i))
    (h.limit hx hD a.curlBound ha hd hφ hg) (fun n i => a.modes dom x (φ n) i)

theorem Impulse.strong (a : Impulse m l C M u U x' F' J)
    (h : Moments dom m u J D' B')
    (hx : Tendsto x' atTop (𝓝 x)) (hD : WeakLoad D' D)
    (ha : ∀ n, DriftDistance (B' n) B (d n)) (hd : Tendsto d atTop (𝓝 0))
    (hF : WeakLoad F' F) (htan : x ∈ Solenoidal Ω)
    (hT : 0 ≤ T) (hB : Bounded B N) (hw : Solves l 1 x B (F + D) w) :
    Tendsto (fun n => (val Ω).compLpL 2 (time T) (u n)) atTop
      (𝓝 ((val Ω).compLpL 2 (time T) w)) := by
  apply by_subsequences
  intro φ hφ
  refine (a.compact dom hT φ).elim fun σ hσ => hσ.elim fun v hv => ?_
  have he := a.identify h hx hD ha hd hF htan hT (φ := φ ∘ σ) (w := v)
    (hφ.comp hv.1.tendsto_atTop) hv.2.1 hv.2.2.2
  have heq : v = w := unique_graph dom hT hB he hw
  subst v
  exact ⟨σ,hv.2.1⟩

end SingleControl.AppendixWall
