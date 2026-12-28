module

public import SingleControl.PulseFixedFamily

/-!
# A tail of auxiliary solutions for an ordinary sequence
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 850000

variable {L δ x y T Δ C K γ β B₀ : ℝ} {m : ℕ} {A E Γ : Set Plane} {f : Frame L}
  {Y : Plane → Plane} {φ : Fin m → ℝ → ℝ} {d : ListData m}
  {N : ℕ → ℕ} {h : ℕ → ℝ} {dom : Domain (interior A) Γ}
  {Z : ℕ → ℝ → Scalar (interior A)} {l : VelocityInterpolation (interior A) K}
  {X₀ : H (interior A)} {F : Load (interior A) T}
  {b : ℝ} {body : Lp (H (interior A)) 2 (time T)}
  {B : V (interior A) T →L[ℝ] Load (interior A) T}

theorem FixedMesh.tail (hT : 0 ≤ T)
    (h₀ : ∀ n, 0 < h n) (ht : Tendsto h atTop (𝓝 0))
    (v : ℕ → V (interior A) T)
    (q : ∀ n, FixedMesh dom T Δ γ (h n) β C (d.slots (n := N n) x (h n) (h₀ n)) (Z n)
      l (F+B (v n)) (v n))
    (hβ : 0 ≤ β) (hstart : ∀ n, recover dom (Z n 0) = X₀)
    (hW : ∀ n, (q n).W = (q 0).W) (hid : ∀ n, (q n).moved = (q n).old)
    (hB : Bounded B B₀) :
    ∃ (k : ℕ) (D : ℝ)
      (a : ∀ n, Auxiliary dom T Δ (h (n+k)) D (d.slots (n := N (n+k)) x (h (n+k))
        (h₀ (n+k))) (Z (n+k))),
      (∀ n, (a n).Equation l X₀ (v (n+k)) (F+B (v (n+k)))) ∧
      (∀ n, (a n).W = (a 0).W) ∧ (∀ n, (a n).moved = (a n).old) ∧
      (∀ n, (a n).incoming = (q (n+k)).incoming) ∧
      (∀ n, ∀ t ∈ Icc 0 T, ‖recover dom (Z (n+k) t)‖ ≤ D) ∧
      (∀ n, ‖(curl (interior A)).compLpL 2 (time T) (v (n+k))‖ ≤ D) := by
  let X := max ‖X₀‖ ‖F‖
  have hd' := FixedMesh.uniform dom hT (q 0).schedule.gap hβ (q 0).nn Δ B₀ X l hB
  obtain ⟨D,_,hd⟩ := hd'
  have hht : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall h₀⟩
  have hk' := eventually_atTop.mp (hht.eventually hd)
  obtain ⟨k,hk⟩ := hk'
  have hg (n : ℕ) := hk (n+k) (Nat.le_add_left _ _) (Fin (N (n+k)) × Fin m)
    (d.slots x (h (n+k)) (h₀ (n+k))) (Z (n+k)) F (v (n+k)) (q (n+k))
    (by rw [hstart]; exact le_max_left _ _) (le_max_right _ _)
  choose a ha using (fun n => (hg n).2.2)
  have he (n : ℕ) : (a n).Equation l X₀ (v (n+k)) (F+B (v (n+k))) := by
    have h := (ha n).1
    exact ⟨h.represents,h.initial.trans (hstart (n+k)),h.integrated⟩
  have hw (n : ℕ) : (a n).W = (a 0).W :=
    ((ha n).2.1.trans (hW _)).trans ((ha 0).2.1.trans (hW _)).symm
  have hi (n : ℕ) : (a n).moved = (a n).old :=
    ((ha n).2.2.2.1.trans (hid _)).trans (ha n).2.2.1.symm
  exact ⟨k,D,a,he,hw,hi,fun n => (ha n).2.2.2.2.1,
    fun n => (hg n).1,fun n => (hg n).2.1⟩

end SingleControl.Pulse.Cartesian
