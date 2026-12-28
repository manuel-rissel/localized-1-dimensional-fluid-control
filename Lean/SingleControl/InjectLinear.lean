module
public import SingleControl.InjectTrain
public import Boundary.WallDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Superposition for wall heat packets -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {u : Plane → ℝ} {f : ℝ → Plane → ℝ}

theorem same_heat (dom : Domain Ω Γ) (hp : WallPath 1 S 0 z G f)
    (hq : WallPath 1 S 0 w J f) (he : z 0 = w 0) {t : ℝ} (ht : t ∈ Icc 0 S) :
    z t = w t := by
  have hx : ∀ᵐ x ∂volume.restrict Ω, (z-w) 0 x = 0 := by
    rw [Pi.sub_apply,he,sub_self]
    exact Lp.coeFn_zero ℝ 2 _
  have h := (hp.sub hq).zero dom zero_le_one hx
    (Eventually.of_forall fun _ _ _ => sub_self _) ht
  exact sub_eq_zero.mp h

theorem wall_zero (dom : Domain Ω Γ) (S : ℝ) :
    WallPath 1 S 0 (0 : ℝ → Scalar Ω) 0 (fun _ _ => 0) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  have h := wall_constant 1 S (0 : ℝ → Scalar Ω →L[ℝ] H Ω)
    (zero_bound Ω S) (Eventually.of_forall (fun _ => drift_zero Ω)) 0
  have he : Lp.const 2 (volume.restrict Ω) (0:ℝ) = 0 := by
    apply Lp.ext
    exact (Lp.coeFn_const _ _ _).trans (Lp.coeFn_zero _ _ _).symm
  rw [he] at h
  exact h

theorem wall_train (dom : Domain Ω Γ) (r : ℝ) (c : Fin n → ℝ)
    {P : Fin n → ℝ → Scalar Ω} {Y : Fin n → ℝ → H Ω}
    (hp : ∀ j, WallPath 1 (r^2) 0 (P j) (Y j) (fun t x => signal r (b j) t * u x)) :
    WallPath 1 (r^2) 0 (∑ j, c j • P j) (∑ j, c j • Y j)
      (fun t x => signal r (train b c) t * u x) := by
  have hs (s : Finset (Fin n)) :
      WallPath 1 (r^2) 0 (∑ j ∈ s, c j • P j) (∑ j ∈ s, c j • Y j)
        (fun t x => ∑ j ∈ s, c j * (signal r (b j) t * u x)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using wall_zero dom (r^2)
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact ((hp j).smul _).add ih
  have he : (fun t x => signal r (train b c) t * u x) =
      (fun t x => ∑ j, c j * (signal r (b j) t * u x)) := by
    funext t x
    simp only [signal,train,Finset.sum_div,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [he]
  exact hs _

theorem packet_family (dom : Domain Ω Γ) (hr : 0 < r)
    {L : Lift Ω u} (hl : Scaled L K r) (hb : ∀ j, ContDiff ℝ ∞ (b j))
    (hs : ∀ j, tsupport (b j) ⊆ Ioo 0 1) :
    ∃ (P : Fin n → ℝ → Scalar Ω) (Y : Fin n → ℝ → H Ω),
    (∀ j, WallPath 1 (r^2) 0 (P j) (Y j) (fun t x => signal r (b j) t*u x)) ∧
    (∀ j, P j 0 = 0) := by
  have h (j) : ∃ (P : ℝ → Scalar Ω) (Y : ℝ → H Ω),
      WallPath 1 (r^2) 0 P Y (fun t x => signal r (b j) t*u x) ∧ P 0 = 0 := by
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1)
      ((hb j).continuous.prodMk (smooth_deriv (hb j)).continuous).continuousOn
    have h₁ := signal_pulse hr (hb j) (hs j) (abs_nonneg M) (fun t ht => by
      have ht' := (hM t ht).trans (le_abs_self _)
      simpa only [Prod.norm_def,max_le_iff,Real.norm_eq_abs] using ht')
    obtain ⟨P,Y,hp,h₀,_⟩ := heat_profile dom hr hl h₁
    exact ⟨P,Y,hp,h₀⟩
  choose P Y hh using h
  exact ⟨P,Y,fun j => (hh j).1,fun j => (hh j).2⟩

end SingleControl.Injection
