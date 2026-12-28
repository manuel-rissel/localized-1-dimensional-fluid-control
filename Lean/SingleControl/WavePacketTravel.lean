module
public import SingleControl.WavePacketCenter
public import SingleControl.WavePacketDecode
public import SingleControl.WavePacketFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Passage from bounded representatives to all initial depths -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket.Word

open Filter Set Real
open scoped ContDiff Topology

variable {U K : Set ℝ} {T κ ε d R : ℝ} {H : Ham} {J : Type} [Fintype J]
  {w : J → ℝ → ℝ}

theorem Follows.decode {W : Script} {n : ℕ} {u : ℝ → ℝ × ℝ} {b : ℝ × ℝ} {q : ℝ}
    (h : Follows U (b,q) W T ε κ n u) (m : ℤ) (hq : 0 < q) (hq' : q ≤ 1) :
    Follows U (b,1) W T ε κ n (fun s => u s + offset q + turn m) := by
  obtain ⟨p,hp,hend,hstep⟩ := h
  refine ⟨fun i => p i + offset q + turn m,by simp only [hp],?_,?_⟩
  · simpa only [dist_add_right] using hend
  intro i hi
  have hdec := (hstep i hi).fiber.decode m hq.ne'
  apply hdec.mono
  rintro _ ⟨y,⟨hy,hyb⟩,rfl⟩
  change y.1 = (b,q) at hyb
  constructor
  · have hoff : 0 ≤ (offset q).2 :=
      neg_nonneg.mpr (log_nonpos (sq_nonneg _) (by nlinarith))
    simp only [restore,hyb,Prod.snd_add,add_zero]
    exact hy.1.trans_le (le_add_of_nonneg_right hoff)
  · intro s hs
    exact (restore_dist (x := y) (y := ((b,q),u s)) m hyb).trans_lt (hy.2 s hs)

/-- A target path and one and the same elementary script per subdivision.
The scalar c can be positive, negative or zero. -/
theorem track_all_depths {b : ℝ × ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hx : Realizes (elementary U) (target b H))
    (h : Smooth H) (hp : Function.Periodic H (2 * π))
    (hd : 0 < d) (hr : d < R) (hz : ∀ x D, D ≤ d ∨ R ≤ D → H x D = 0)
    (A c : ℝ) (hk : 0 < κ) (ht : 0 < T) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ W : Script, ∀ v : ℝ × ℝ, ‖v‖ ≤ A → |b v| ≤ 1 →
      ∀ z : ℝ × ℝ, κ ≤ z.2 → ∃ u : ℝ → ℝ × ℝ, u 0 = z ∧
        (∀ s, HasDerivAt u ((c * b v) • field H (u s)) s) ∧
        Follows U (v,1) W T ε (min κ d) n u := by
  have hs : ContDiff ℝ ∞ (c • target b H) := contDiff_const.smul
    (target_smooth hb h (R := R) (fun x D hD => hz x D (Or.inr hD)))
  obtain ⟨B,hB,hpaths⟩ := centered_paths h hp hd hr hz hk T |c| ht (abs_nonneg _)
  let M := max (max A 1) B
  have hM : 0 < M := lt_max_of_lt_right hB
  filter_upwards [follow_lift hs (hx c) hM ht he (lt_min hk hd)] with n hn
  obtain ⟨W,hW⟩ := hn
  refine ⟨W,?_⟩
  intro v hv hb' z hκ
  have hc : |c * b v| ≤ |c| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hb'
  obtain ⟨m,q,u,hq,hq',h₀,hu,hk',hdv,hfull⟩ := hpaths _ hc z hκ
  refine ⟨_,h₀,hfull,Follows.decode (hW (v,q) u ?_) m hq hq'⟩
  intro t htt
  refine ⟨?_,hk' t,?_⟩
  · rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hq]
    exact max_le_max (max_le_max hv hq') (hu t htt)
  · have hv' := (hasDerivAt_const t ((v,q) : Param)).prodMk (hdv t)
    simpa only [Pi.smul_apply,target,translated,ite_eq_right hq.ne',Prod.smul_mk,
      smul_zero,smul_smul] using hv'

end SingleControl.WavePacket.Word
