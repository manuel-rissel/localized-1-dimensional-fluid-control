module
public import SingleControl.AppendixWallImpulseDrift

/-! # Weak trace convergence and strong drift convergence after cell averaging -/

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

/-- A physical wall load is allowed to vary weakly in time and space. -/
def WeakLoad (D' : ℕ → Load Ω T) (D : Load Ω T) : Prop :=
  ∀ L : Load Ω T →L[ℝ] ℝ, Tendsto (fun n => L (D' n)) atTop (𝓝 (L D))

theorem WeakLoad.of_weak {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] Load Ω T) {g : ℕ → E} {y : E}
    (h : ∀ A : E →L[ℝ] ℝ, Tendsto (fun n => A (g n)) atTop (𝓝 (A y))) :
    WeakLoad (fun n => L (g n)) (L y) := fun A => h (A.comp L)

theorem WeakLoad.prefix (h : WeakLoad D' D) (z : X Ω) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => ∫ r in (0:ℝ)..t, D' n r z) atTop (𝓝 (∫ r in (0:ℝ)..t, D r z)) := by
  obtain ⟨L,hL⟩ := load_integral ht z
  simpa only [hL] using h L

theorem drift_error (dom : Domain Ω Γ) {t : ℝ} (z : X Ω) (ht : t ∈ Icc 0 T)
    (hb : ∀ n, ‖(curl Ω).compLpL 2 (time T) (u n)‖ ≤ M)
    (ha : ∀ n, DriftDistance (B' n) B (d n)) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => (∫ r in (0:ℝ)..t, B' n (u n) r z) -
      (∫ r in (0:ℝ)..t, B (u n) r z)) atTop (𝓝 0) := by
  have hi : 0 ≤ inverseNorm dom := by unfold inverseNorm; positivity
  have hu (n) := (inverse_time dom (u n)).trans (mul_le_mul_of_nonneg_left (hb n) hi)
  have hf (n) := (drift_prefix_bound z ht (ha n) (u n)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu n) (norm_nonneg _))
      (by positivity))
  apply squeeze_zero_norm hf
  simpa using (hd.norm.mul_const (inverseNorm dom * M)).const_mul (‖curl Ω‖ * ‖val Ω z‖)

/-- Cumulative cancellation of the oscillatory part of the slot and jump terms, tested
only on individual Dirichlet eigenfunctions. The two integrals have distinct signs
already incorporated in their load operators. -/
def Moments (dom : Domain Ω Γ) (m : DirichletModes Ω) (u : ℕ → V Ω T)
    (J : ℕ → ℝ → X Ω → ℝ) (D' : ℕ → Load Ω T)
    (B' : ℕ → V Ω T →L[ℝ] Load Ω T) : Prop :=
  ∀ i, ∀ t ∈ Icc 0 T, Tendsto (fun n => J n t (dom.modeJet m i) -
    ((∫ r in (0:ℝ)..t, D' n r (dom.modeJet m i)) +
     (∫ r in (0:ℝ)..t, B' n (u n) r (dom.modeJet m i)))) atTop (𝓝 0)

private theorem assemble {j a b c p : ℕ → ℝ} {A B : ℝ}
    (hp : Tendsto p atTop (𝓝 0)) (hj : Tendsto (fun n => j n - (a n + b n)) atTop (𝓝 0))
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto (fun n => b n - c n) atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 B)) :
    Tendsto (fun n => p n + j n) atTop (𝓝 (A + B)) := by
  simpa only [zero_add,sub_add_cancel] using hp.add (hj.add (ha.add (hb.add hc)))

private theorem prefix_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A G : Lp (E →L[ℝ] ℝ) 2 (time T)) (z : E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ r in (0:ℝ)..t, (A + G) r z) =
    (∫ r in (0:ℝ)..t, A r z) + (∫ r in (0:ℝ)..t, G r z) := by
  obtain ⟨L,hL⟩ := load_integral ht z
  rw [← hL (A+G),← hL A,← hL G,map_add]

private theorem shifted {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (y : H Ω)
    (hx : Tendsto x' atTop (𝓝 x)) :
    Tendsto (fun n => ⟪y,x' (φ n) - x⟫_ℝ) atTop (𝓝 0) := by
  have hp := (tendsto_const_nhds (x := y)).inner (𝕜 := ℝ)
    ((hx.comp hφ).sub_const x)
  rw [sub_self,inner_zero_right] at hp
  exact hp

theorem Moments.limit (h : Moments dom m u J D' B')
    (hx : Tendsto x' atTop (𝓝 x)) (hD : WeakLoad D' D)
    (hb : ∀ n, ‖(curl Ω).compLpL 2 (time T) (u n)‖ ≤ M)
    (ha : ∀ n, DriftDistance (B' n) B (d n)) (hd : Tendsto d atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hg : ∀ L : V Ω T →L[ℝ] ℝ, Tendsto (fun n => L (u (φ n))) atTop (𝓝 (L w)))
    (i : m.ι) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => ⟪(m.velocity i).val,x' (φ n) - x⟫_ℝ + J (φ n) t (dom.modeJet m i))
      atTop (𝓝 (∫ r in (0:ℝ)..t, (D + B w) r (dom.modeJet m i))) := by
  let z := dom.modeJet m i
  have hp := shifted hφ (m.velocity i).val hx
  have hB : WeakLoad (fun n => B (u (φ n))) (B w) := fun L => hg (L.comp B)
  rw [prefix_add D (B w) _ ht]
  refine assemble (p := fun n => ⟪(m.velocity i).val,x' (φ n) - x⟫_ℝ)
    (j := fun n => J (φ n) t z)
    (a := fun n => ∫ r in (0:ℝ)..t, D' (φ n) r z)
    (b := fun n => ∫ r in (0:ℝ)..t, B' (φ n) (u (φ n)) r z)
    (c := fun n => ∫ r in (0:ℝ)..t, B (u (φ n)) r z) hp ?_ ?_ ?_ ?_
  · exact (h i t ht).comp hφ
  · exact (hD.prefix z ht).comp hφ
  · exact (drift_error dom z ht hb ha hd).comp hφ
  · exact hB.prefix z ht

end SingleControl.AppendixWall
