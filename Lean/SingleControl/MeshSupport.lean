module
public import SingleControl.MeshPhysical
public import SingleControl.MeshGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Joining smooth controls with common compact supports -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d s e w η ε : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

open SingleControl.Pulse (primitive)
variable {B' : L → ℝ → ℝ} {v l : ℝ}

def Supported (a b : ℝ) (B : L → ℝ → ℝ) :=
  ∃ J, Cone.Background b b J B ∧ J ⊆ Ioo a b

theorem Supported.smooth (h : Supported a b B) (y) : ContDiff ℝ ∞ (B y) := by
  obtain ⟨_,hb,_⟩ := h
  exact (hb.valid y).smooth

theorem Supported.piece (h : Supported a b B) (y) :
    ∃ w e, Piece a b w e (B y) := by
  obtain ⟨_,hb,hj⟩ := h
  have hc : Continuous (primitive (B y)) :=
    intervalIntegral.continuous_primitive (hb.valid y).smooth.continuous.intervalIntegrable 0
  obtain ⟨e,he⟩ := (isCompact_Icc (a := 0) (b := b)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨_,e,(hb.valid y).smooth,?_,(hb.common y).trans hj,rfl,?_⟩
  · exact hb.compact.of_isClosed_subset (isClosed_tsupport _) (hb.common y)
  intro t ht
  simpa only [Real.norm_eq_abs] using he t ht

theorem Supported.join (h : Supported a b B) (h' : Supported b T B')
    (ha : 0 ≤ a) (hab : a ≤ b) (ht : b ≤ T) : Supported a T (B+B') := by
  obtain ⟨I,hb,hi⟩ := h
  obtain ⟨J,hc,hj⟩ := h'
  have hu : I ∪ J ⊆ Ioo a T := union_subset (hi.trans (Ioo_subset_Ioo_right ht))
    (hj.trans (Ioo_subset_Ioo_left hab))
  refine ⟨I ∪ J,background (fun y => (hb.valid y).smooth.add (hc.valid y).smooth)
    (hb.compact.union hc.compact) (hu.trans (Ioo_subset_Ioo_left ha)) ?_ ?_,hu⟩
  · exact fun y => (tsupport_add (B y) (B' y)).trans (union_subset_union (hb.common y) (hc.common y))
  intro n
  apply ((hb.joint n).add (hc.joint n)).congr
  rintro ⟨y,t⟩
  have h₁ : ContDiff ℝ n (B y) := (hb.valid y).smooth.of_le (by simp)
  have h₂ : ContDiff ℝ n (B' y) := (hc.valid y).smooth.of_le (by simp)
  exact (iteratedDeriv_add (h₁.contDiffAt (x := t)) h₂.contDiffAt).symm

theorem Supported.chain (h : Supported a b B) (h' : Supported b d B') (hab : a ≤ b)
    (ht : b ≤ d) {y : L} (hu : Acts dom c Y φ a b f (B y) x q)
    (hv : Acts dom c Y φ b d f (B' y) (recover dom q) z) :
    Acts dom c Y φ a d f ((B+B') y) x z := by
  obtain ⟨_,_,h₁⟩ := h.piece y
  obtain ⟨_,_,h₂⟩ := h'.piece y
  exact Acts.join h₁ h₂ hab ht hu hv

theorem primitive_sum (h : Continuous α) (h' : Continuous β) (t : ℝ) :
    primitive (α+β) t = primitive α t + primitive β t := by
  simp only [primitive,Pi.add_apply]
  rw [intervalIntegral.integral_add (h.intervalIntegrable _ _) (h'.intervalIntegrable _ _)]

theorem Supported.later (h : Supported a b B) (y) {t : ℝ} (ht : b ≤ t) :
    primitive (B y) t = primitive (B y) b := by
  obtain ⟨_,_,h₁⟩ := h.piece y
  exact (h₁.post ht).trans h₁.total.symm

end SingleControl.Mesh
