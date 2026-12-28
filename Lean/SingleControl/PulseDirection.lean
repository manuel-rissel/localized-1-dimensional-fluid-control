module

public import SingleControl.PulseShift
public import SingleControl.PulseAveraging
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Physical directions from a smooth planar field

Smoothness of the normal follows from its Frenet equation at every
derivative order. The physical direction is the first moment evaluated
at the amplitude times the outward normal flux, times the trace amplitude.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

variable {L δ e ρ : ℝ} {A E : Set Plane} {f : Frame L}
  {Y : Plane → Plane} {a b : ℝ → ℝ} {u : Flow}

namespace Frame

lemma smooth_normal (f : Frame L) : ContDiff ℝ (⊤ : ℕ∞) f.n := by
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => simpa using f.cn
  | succ n ih =>
    have he : deriv f.n = fun s => f.k s • rotate (f.n s) := funext fun s => (f.dn s).deriv
    rw [Nat.cast_succ,contDiff_succ_iff_deriv,he]
    exact ⟨fun s => (f.dn s).differentiableAt,by simp,
      (contDiff_infty.mp f.smoothK n).smul (ih.snd.neg.prodMk ih.fst)⟩

lemma smooth_point (f : Frame L) : ContDiff ℝ (⊤ : ℕ∞) f.point := by
  have he : deriv f.point = f.T := funext fun s => (f.dpoint s).deriv
  rw [contDiff_infty_iff_deriv,he]
  exact ⟨fun s => (f.dpoint s).differentiableAt,f.smooth_normal.snd.neg.prodMk f.smooth_normal.fst⟩

lemma smooth_flux (f : Frame L) (hY : ContDiff ℝ (⊤ : ℕ∞) Y) :
    ContDiff ℝ (⊤ : ℕ∞) (f.flux Y) := by
  have h := hY.comp f.smooth_point
  exact (h.fst.mul f.smooth_normal.fst).add (h.snd.mul f.smooth_normal.snd)

lemma period_flux (f : Frame L) (Y : Plane → Plane) : Function.Periodic (f.flux Y) L := by
  intro s
  simp only [flux,f.period s,f.periodN s]

lemma scale_flux (f : Frame L) (Y : Plane → Plane) (A s : ℝ) :
    f.flux (A • Y) s = A * f.flux Y s := by
  simp [flux,dot,mul_add,mul_assoc]

lemma profiles (f : Frame L) (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hp : Function.Periodic a L) (hb : Shape b) (C : ℝ) :
    Profiles b (C • a) (f.flux (C • Y)) L :=
  ⟨f.length,hb,contDiff_const.smul ha,
    f.smooth_flux (contDiff_const.smul hY),fun s => congrArg (C • ·) (hp s),f.period_flux _⟩

end Frame

/-- A passive packet for the actual time signal of a slot. -/
def ForSlot (f : Frame L) (A : Set Plane) (Y : Plane → Plane) (φ : ℝ → ℝ)
    (p : Slot) (u : Flow) :=
  ClassicalFlow A (p.A • Y) p.shape p.stop p.r u ∧
    BoundaryData f u (p.A • φ) p.shape p.stop p.r

theorem ForSlot.equation {p : Slot} (h : ForSlot f A Y a p u) {t : ℝ}
    (ht : t ∈ p.window) {x : Plane} (hx : x ∈ interior A) :
    HasDerivAt (fun q => u q x)
      (laplace (u t) x - p.signal t * fderiv ℝ (u t) x (Y x)) t := by
  refine (h.1.pde _ ht _ hx).congr_deriv ?_
  simp only [Pi.smul_apply,map_smul,smul_eq_mul,phase,Slot.signal,Slot.phase]
  ring

theorem ForSlot.wall {p : Slot} (h : ForSlot f A Y a p u) {t : ℝ}
    (ht : t ∈ Icc (p.stop-p.r^2) p.stop) (s : ℝ) :
    u t (f.point s) = p.signal t * a s := by
  rw [h.2 _ ht s]
  simp only [Pi.smul_apply,smul_eq_mul,phase,Slot.signal,Slot.phase]
  ring

variable {m : ℕ}

def direction (f : Frame L) (Y : Plane → Plane) (d : ListData m)
    (φ : Fin m → ℝ → ℝ) (j : Fin m) (s : ℝ) :=
  d.A j * φ j s * (d.valid j).M (d.A j * f.flux Y s)

lemma direction_smooth (f : Frame L) (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (d : ListData m) {φ : Fin m → ℝ → ℝ} (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j))
    (j : Fin m) : ContDiff ℝ (⊤ : ℕ∞) (direction f Y d φ j) :=
  (contDiff_const.mul (hφ j)).mul ((d.valid j).cell_sign.1.comp
    (contDiff_const.mul (f.smooth_flux hY)))

def response (f : Frame L) (Y : Plane → Plane) (d : ListData m)
    (φ : Fin m → ℝ → ℝ) (ξ : Plane → ℝ) (j : Fin m) :=
  ∫ s in Ico (0:ℝ) L, direction f Y d φ j s * f.normal ξ s

end SingleControl.Pulse.Cartesian
