module

public import SingleControl.PacketCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A smoothly reduced Hamiltonian at the edges of the level band
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave.Edge
open Set Filter Topology
open WavePacket WavePacket.Word PacketCut
open scoped ContDiff NNReal

set_option maxHeartbeats 800000

variable {J P : Type} {U K : Set ℝ} {w : J → ℝ → ℝ} {j : J}
  {A d R κ ε T c N l r θ m a M α : ℝ} {H H' : Ham} {B : PacketCut.Band J P}
  {W G : List (Leg U)} {b : P → ℝ}


def scaled (H : Ham) (c : ℝ) : Ham := fun x D => c * H x D

theorem scaled_one (H : Ham) : scaled H 1 = H := by
  funext x D
  exact one_mul _

theorem localized (h : Localized H A d R) (c : ℝ) : Localized (scaled H c) A d R := by
  refine ⟨h.smooth.scale c,?_,?_,?_,?_⟩
  · intro x
    unfold scaled
    rw [h.periodic]
  · intro x D hd
    rw [scaled,h.zero _ _ hd,mul_zero]
  · intro z hz
    unfold scaled
    rw [field_scale,Pi.smul_apply,h.off _ hz,smul_zero]
  intro z hz
  filter_upwards [h.support _ hz] with x hx
  change H x.1 x.2 = 0 at hx
  rw [scaled,hx,mul_zero]
  rfl

theorem lip {L : ℝ≥0} (hl : LipschitzWith L (field H)) (hc : c ∈ Icc (0:ℝ) 1) :
    LipschitzWith L (field (scaled H c)) := by
  unfold scaled
  rw [field_scale]
  apply LipschitzWith.of_dist_le_mul
  intro z y
  refine (dist_smul_le c _ _).trans ((mul_le_of_le_one_left dist_nonneg ?_).trans
    (hl.dist_le_mul z y))
  rw [Real.norm_eq_abs,abs_of_nonneg hc.1]
  exact hc.2

theorem motion_of_scaled {n : ℕ} (ht : ∀ t ∈ K, Motion {t} w j H d κ T ε c n W) :
    Motion K w j H d κ T ε c n W := by
  intro i t h
  exact ht _ h i t (mem_singleton t)

end SingleControl.CollarWave.Edge
