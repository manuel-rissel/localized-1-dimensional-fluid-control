module
public import SingleControl.WavePacketCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Smooth Hamiltonians supported in one patch per period

An open chart is a little wider than a period. Two representatives in
different charts can overlap only where the cutoff is already zero.
-/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open Set Real Filter WavePacket WavePacket.Word
open scoped ContDiff Topology

def patch (A d R : ℝ) : Set (ℝ × ℝ) := {z | |z.1| < A ∧ d < z.2 ∧ z.2 < R}

theorem patch_open (A d R : ℝ) : IsOpen (patch A d R) :=
  (isOpen_lt continuous_fst.abs continuous_const).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))

structure Localized (H : Ham) (A d R : ℝ) : Prop where
  smooth : Smooth H
  periodic : Function.Periodic H (2*π)
  zero : ∀ x D, D ≤ d ∨ R ≤ D → H x D = 0
  off : ∀ z, (∀ m : ℤ, z - turn m ∉ patch A d R) → field H z = 0
  support : ∀ z, (∀ m : ℤ, z - turn m ∉ patch A d R) →
    (fun y : ℝ × ℝ => H y.1 y.2) =ᶠ[𝓝 z] 0

variable {A d R : ℝ} {H : Ham} {z : ℝ × ℝ}

theorem near_turn_unique {m n : ℤ} (h : |(z - turn m).1| < A)
    (k : |(z - turn n).1| < 2*π-A) : m = n := by
  by_contra hne
  have h₁ : (1:ℝ) ≤ |((n-m : ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hne))
  have h₂ : 2*π ≤ |(z - turn m).1 - (z - turn n).1| := by
    rw [show (z - turn m).1 - (z - turn n).1 = ((n-m : ℤ):ℝ)*(2*π) by
      simp only [Prod.fst_sub,turn,Int.cast_sub]; ring,
      abs_mul, abs_of_pos (show 0 < 2*π from mul_pos two_pos pi_pos)]
    exact le_mul_of_one_le_left (mul_pos two_pos pi_pos).le h₁
  linarith [h₂.trans (abs_sub _ _)]

theorem chart_exists (z : ℝ × ℝ) : ∃ m : ℤ, |(z-turn m).1| ≤ π := by
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico (mul_pos two_pos pi_pos) z.1 (-π)
  rw [show -π + 2*π = π by ring, zsmul_eq_mul] at hm
  exact ⟨m,abs_le.mpr ⟨hm.1,hm.2.le⟩⟩

theorem field_congr {F : Ham}
    (e : (fun y : ℝ × ℝ => H y.1 y.2) =ᶠ[𝓝 z] (fun y => F y.1 y.2)) :
    field H z = field F z := by
  have hd : H z.1 =ᶠ[𝓝 z.2] F z.1 :=
    e.comp_tendsto (show ContinuousAt (fun D => (z.1,D)) z.2 from
      (continuous_const.prodMk continuous_id).continuousAt)
  have hx : (fun x => H x z.2) =ᶠ[𝓝 z.1] (fun x => F x z.2) :=
    e.comp_tendsto (show ContinuousAt (fun x => (x,z.2)) z.1 from
      (continuous_id.prodMk continuous_const).continuousAt)
  simp only [field,dd,dx,hd.deriv_eq,hx.deriv_eq]

theorem field_zero (e : (fun y : ℝ × ℝ => H y.1 y.2) =ᶠ[𝓝 z] 0) :
    field H z = 0 := by
  rw [field_congr (F := 0) e]
  simp [field,dd,dx]

/-- Smooth periodization of a Hamiltonian with support strictly inside a chart. -/
theorem periodize {f : ℝ × ℝ → ℝ} (ha : A < π) (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ patch A d R) :
    ∃ H : Ham, Localized H A d R ∧
      ∀ z : ℝ × ℝ, |z.1| < π → (fun y : ℝ × ℝ => H y.1 y.2) =ᶠ[𝓝 z] f := by
  choose m hm using chart_exists
  let F (z : ℝ × ℝ) := f (z - turn (m z))
  let H : Ham := fun x D => F (x,D)
  have close (z : ℝ × ℝ) : |(z - turn (m z)).1| < 2*π-A := by linarith [hm z]
  have val (z : ℝ × ℝ) (n : ℤ) (hn : |(z - turn n).1| < 2*π-A) :
      F z = f (z - turn n) := by
    by_cases h : m z = n
    · simp only [F,h]
    have he : z - turn (m z) ∉ tsupport f := fun h' => h (near_turn_unique (hs h').1 hn)
    have he' : z - turn n ∉ tsupport f :=
      fun h' => h (near_turn_unique (hs h').1 (close z)).symm
    exact (image_eq_zero_of_notMem_tsupport he).trans (image_eq_zero_of_notMem_tsupport he').symm
  have localval (z : ℝ × ℝ) (n : ℤ) (hn : |(z - turn n).1| < 2*π-A) :
      F =ᶠ[𝓝 z] (fun y => f (y - turn n)) := by
    have hc : Continuous (fun y : ℝ × ℝ => |(y - turn n).1|) :=
      (continuous_id.sub continuous_const).fst.abs
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hn] with y hy
    exact val y n hy
  have off (z : ℝ × ℝ) (ho : ∀ n : ℤ, z - turn n ∉ patch A d R) :
      F =ᶠ[𝓝 z] 0 := by
    have hn : z - turn (m z) ∉ tsupport f := fun h => ho _ (hs h)
    have hc : ContinuousAt (fun y => y - turn (m z)) z :=
      (continuous_id.sub continuous_const).continuousAt
    exact (localval z _ (close z)).trans ((notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto hc)
  refine ⟨H,⟨?_,?_,?_,fun z ho => field_zero (off z ho),off⟩,?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun z => ?_
    have hg : ContDiff ℝ ∞ (fun y => f (y - turn (m z))) :=
      hf.comp (contDiff_id.sub contDiff_const)
    exact hg.contDiffAt.congr_of_eventuallyEq (localval z _ (close z))
  · intro x
    funext D
    let z := (x,D)
    have he : (x + 2*π,D) - turn (m z+1) = z - turn (m z) := by
      ext <;> simp [turn,z]; ring
    change F (x + 2*π,D) = F z
    rw [val _ (m z+1) (by rw [he]; exact close z),he]
  · intro x D hD
    have hn : ∀ n : ℤ, (x,D) - turn n ∉ patch A d R := by
      intro n h
      have h' : d < D ∧ D < R := by simpa [turn] using h.2
      exact hD.elim (not_le.mpr h'.1) (not_le.mpr h'.2)
    exact (off _ hn).eq_of_nhds
  · intro z hz
    have h₀ : turn 0 = 0 := by simp [turn]
    have he := localval z 0 (by rw [h₀,sub_zero]; linarith)
    simpa only [h₀,sub_zero] using he

/-- The compact core can have arbitrary shape. Closed obstacles are avoided
on a neighbourhood. Their angular representatives lie in the central chart. -/
theorem localize {K O : Set (ℝ × ℝ)} (ha : A < π) (hk : IsCompact K)
    (ho : IsClosed O) (ho' : ∀ z ∈ O, |z.1| < π) (hi : K ⊆ patch A d R \ O)
    (F : Ham) (hf : Smooth F) :
    ∃ H : Ham, Localized H A d R ∧ (∀ z ∈ K, ∀ m : ℤ, field H (z + turn m) = field F z) ∧
      (∀ z ∈ O, ∀ m : ℤ, field H (z + turn m) = 0) := by
  have hu := (patch_open A d R).sdiff ho
  obtain ⟨V,hv,hkv,hvu,hvk⟩ := exists_open_between_and_isCompact_closure hk hu hi
  obtain ⟨W,hw,hvw,hwu,_⟩ := exists_open_between_and_isCompact_closure hvk hu hvu
  obtain ⟨χ,hχ,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hw hvk.isClosed hvw
  let f := fun z : ℝ × ℝ => χ z * F z.1 z.2
  have hsub : tsupport f ⊆ patch A d R \ O := by
    have hc : tsupport χ = closure W := congrArg closure hs
    exact tsupport_mul_subset_left.trans (hc.trans_subset hwu)
  obtain ⟨H,hl,hg⟩ := periodize ha (f := f) (hχ.mul hf) (hsub.trans sdiff_subset)
  refine ⟨H,hl,?_,?_⟩
  · intro z hz m
    rw [field_turn hl.smooth hl.periodic]
    apply field_congr
    apply (hg z ((hi hz).1.1.trans ha)).trans
    filter_upwards [hv.mem_nhds (hkv hz)] with y hy
    exact show χ y * F y.1 y.2 = F y.1 y.2 by rw [(he y).mp (subset_closure hy),one_mul]
  · intro z hz m
    rw [field_turn hl.smooth hl.periodic]
    exact field_zero ((hg z (ho' z hz)).trans
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => (hsub h).2 hz)))

end SingleControl.PacketCut
