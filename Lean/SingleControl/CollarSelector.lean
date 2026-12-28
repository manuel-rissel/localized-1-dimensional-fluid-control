module

public import SingleControl.CollarReduced
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Common clock for the plateau and every transition level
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


variable [Fintype J]

/-- Each transition height uses the identical list with a level-dependent
target Hamiltonian. At the plateau the target is unchanged. -/
theorem motion (B : PacketCut.Band J P)
    (hb : ∀ i, ∀ t ∈ B.U, ‖(B.w i t,t)‖ ≤ N)
    (hk : IsCompact K) (hi : K ⊆ B.U) (h : Localized H A d R)
    (hd : 0 < d) (hr : d < R) (hκ : 0 < κ) (ht : 0 < T) (he : 0 < ε) :
    ∃ χ : Slow B.U, (∀ t ∈ K, χ t = 1) ∧ (∀ t, χ t ∈ Icc 0 1) ∧
    ∀ᶠ n : ℕ in atTop, ∃ W : List (Leg B.U),
      ∀ t ∈ B.U, Motion {t} B.w B.j (scaled H (χ t)) d κ T ε 1 n W := by
  obtain ⟨χ,ρ,a,hχ,hχ',hρ,ha⟩ :=
    smooth_selector B.j B.op hk hi B.smooth B.nz (fun i => B.weights i B.j)
  let k := Fintype.card J
  have hw := realizes_target k a ρ hρ h.smooth h.periodic (hd.trans hr)
    (fun x D hD => h.zero x D (Or.inr hD))
  refine ⟨χ,hχ,hχ',?_⟩
  filter_upwards [track_all_depths (level_smooth k a) hw h.smooth h.periodic
    hd hr h.zero N 1 hκ ht he] with n hn
  obtain ⟨W,hW⟩ := hn
  refine ⟨plan W,?_⟩
  intro t ht i v hv z hz
  rw [mem_singleton_iff] at hv
  subst v
  have h₀ : level k a (B.w i t,t) = if B.w i t = B.w B.j t then χ t else 0 := ha i t
  have h₁ : |level k a (B.w i t,t)| ≤ 1 := by
    rw [h₀]
    split
    · rw [abs_of_nonneg (hχ' t).1]
      exact (hχ' t).2
    simp
  obtain ⟨u,hu,hdv,hf⟩ := hW _ (hb i t ht) h₁ z hz
  refine ⟨u,hu,?_,?_,hf.route⟩
  · intro s
    unfold scaled
    rw [field_scale,Pi.smul_apply]
    simpa only [one_mul,h₀,ite_smul,one_smul,zero_smul] using hdv s
  intro hne s
  have hc : ContDiff ℝ ∞ (fun x => (1 * level k a (B.w i t,t)) • field H x) :=
    (contDiff_const (c := 1 * level k a (B.w i t,t))).smul h.smooth.field_smooth
  exact (Path.fixed (s := s) hc hdv (by simp [h₀,hne])).symm.trans hu

end SingleControl.CollarWave.Edge
