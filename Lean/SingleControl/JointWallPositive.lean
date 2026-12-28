module
public import SingleControl.JointWallPhysicalLast
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A smooth positive wall amplitude with prescribed integral -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


open Planar.WallData (read read_ae)
variable {G : ℝ → H Ω} {z' : ℝ → Scalar Ω} {g : Signals c d}


variable {A : K → ℝ → ℝ} {f : Drive Ω d} {M C : ℝ} {l : VelocityInterpolation Ω C}


variable {u : Cut.OutwardLift m Y} {ℓ δ : ℝ}


/-- The fixed shape is supported away from both ends. Its size
parameter is chosen only after the duration has been fixed. -/
def positive (d ℓ t : ℝ) := -ℓ * Cut.signal 1 (d/2) (d/4) t

theorem positive_background (hd : 0 < d) :
    Cone.Background d d (Icc (d/2-d/4) (d/2))
      (fun i : Icc (0:ℝ) 1 => positive d i.val) := by
  have hs := Cut.signal_smooth 1 (d/2) (d/4)
  have ha := Cut.signal_support 1 (d/2) (show 0 < d/4 by positivity)
  rw [mul_one] at ha
  refine background (fun _ => contDiff_const.mul hs) isCompact_Icc
    (Icc_subset_Ioo (by linarith) (by linarith)) ?_ ?_
  · intro i
    exact (tsupport_mul_subset_right (f := fun _ => -i.val)
      (g := Cut.signal 1 (d/2) (d/4))).trans ha
  intro n
  unfold positive
  simp_rw [iteratedDeriv_const_mul_field]
  exact (continuous_subtype_val.comp continuous_fst).neg.mul
    ((hs.continuous_iteratedDeriv n (by simp)).comp continuous_snd)

theorem positive_piece (hd : 0 < d) (hℓ : ℓ ∈ Icc (0:ℝ) 1) :
    Piece 0 d ℓ ℓ (positive d ℓ) := by
  have h := (positive_background hd).valid ⟨ℓ,hℓ⟩
  have hi := h.support
  rw [sub_self] at hi
  have hδ : 0 < d/4 := by positivity
  have hb : d/4 ≤ d/2 := by linarith
  have hp (t : ℝ) : Pulse.primitive (positive d ℓ) t =
      -ℓ * Pulse.primitive (Cut.signal 1 (d/2) (d/4)) t := by
    unfold Pulse.primitive positive
    rw [intervalIntegral.integral_const_mul]
  refine ⟨h.smooth,h.compact,hi,?_,?_⟩
  · rw [hp,Cut.signal_after 1 hδ hb (by linarith)]
    ring
  intro t _
  have hc := Cut.signal_primitive zero_le_one hδ hb t
  rw [hp,abs_mul,abs_neg,abs_of_nonneg hℓ.1]
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hc.1,hc.2.trans zero_le_one⟩) hℓ.1).trans
    (mul_one _).le

theorem Reads.free (h : Reads dom Y x f α g q) (hd : 0 < d) (hg : JointTrace c φ α g)
    (ha : ∀ t, α t = 0) : Gap 1 d (⇑f) x q := by
  obtain ⟨_,_,v,U,hv,hU⟩ := h
  have hz : ∀ᵐ t ∂time d, α t • Y = 0 :=
    Eventually.of_forall fun t => by rw [ha t,zero_smul]
  have hw : ∀ᵐ t ∂time d, wallSignal dom c d g t = 0 := by
    filter_upwards [hg,wallSignal_ae dom g] with t ht ht'
    rw [ht',trace_zero ht (ha t),map_zero]
  obtain ⟨p,hp,_⟩ := hv.free_prefix hd.le le_rfl hz hw
  exact ⟨p,reconstruction dom.curl_bijective q,by rw [hp,hU]; rfl,curl_reconstruction _ _⟩

end SingleControl.JointWall
