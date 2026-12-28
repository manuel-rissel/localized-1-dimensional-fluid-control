module
public import SingleControl.LastCutForce

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A free vorticity endpoint read slightly early -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}


open SingleControl.Reset
variable {f g : Drive Ω b} {P : Set (Data Ω b)}

theorem gap_translate (f : Drive Ω b) (hδ : 0 ≤ δ)
    {a : Solenoidal Ω} {q : Scalar Ω} (h : Gap ν (b-δ) (⇑f) a q) :
    Gap ν (b-δ) (fun t => slide f δ (δ+t)) a q := by
  obtain ⟨u,y,hy,hq⟩ := h
  have he : ⇑f =ᵐ[volume.restrict (Icc 0 (b-δ))] fun t => slide f δ (δ+t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [slide,add_sub_cancel_left,indicator_of_mem (show t ∈ Icc 0 b from
      ⟨ht.1,ht.2.trans (sub_le_self _ hδ)⟩)]
  obtain ⟨v,hv⟩ := Cone.Rough.energy_force u he
  exact ⟨v,y,by rw [hv]; exact hy,hq⟩

def early (ν b ε : ℝ) (Z : C(Data Ω b, Scalar Ω)) (r : Data Ω b × ℝ) :=
  let d := min (b/2) |r.2|
  ∀ q, Gap ν (b-d) (⇑r.1.2) r.1.1 q → ‖q-Z r.1‖ < ε

theorem early_near (dom : Domain Ω Γ) (hν : 0 < ν) (hb : 0 < b) (he : 0 < ε)
    {Z : C(Data Ω b, Scalar Ω)} (p : Data Ω b)
    (hp : Gap ν b (⇑p.2) p.1 (Z p)) :
    (p,0) ∈ interior {r | early ν b ε Z r} := by
  obtain ⟨u,y,hy,hz⟩ := hp
  obtain ⟨C,hC,h⟩ := late_strong dom hν hb u (Lp.memLp p.2) hy
  let d (r : Data Ω b × ℝ) := min (b/2) |r.2|
  have hd : Continuous d := continuous_const.min continuous_snd.abs
  have hd' (r) : d r ∈ Icc 0 (b/2) :=
    ⟨le_min (half_pos hb).le (abs_nonneg _),min_le_left _ _⟩
  have hc : Continuous (fun r => u.U (d r)) := u.continuous.comp_continuous hd
    (fun r => ⟨(hd' r).1,(hd' r).2.trans (half_lt_self hb).le⟩)
  let H (r : Data Ω b × ℝ) := Real.sqrt (C * (‖r.1.1.val - u.U (d r)‖^2 +
      ‖shiftAll r.1.2 (d r)-extend p.2‖^2)) + ‖Z p-Z r.1‖
  have hshift : Continuous (fun r : Data Ω b × ℝ => shiftAll r.1.2 (d r)) :=
    shift_continuous.comp (continuous_fst.snd.prodMk hd)
  have hH : Continuous H :=
    (continuous_const.mul (((continuous_fst.fst.subtype_val.sub hc).norm.pow 2).add
      ((hshift.sub continuous_const).norm.pow 2))).sqrt.add
      (continuous_const.sub (Z.continuous.comp continuous_fst)).norm
  have hz' : H (p,0) = 0 := by simp [H,d,min_eq_right (half_pos hb).le,u.initial,shift_zero]
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [(hH.tendsto (p,0)).eventually (gt_mem_nhds (hz'.trans_lt he))] with r hr
  intro q hq
  have hu := h (hd' r) (slide_mem r.1.2 (d r)) (gap_translate _ (hd' r).1 hq)
  rw [hz] at hu
  have hh : ‖q-Z p‖ ≤ Real.sqrt (C * (‖r.1.1.val-u.U (d r)‖^2 +
      ‖shiftAll r.1.2 (d r)-extend p.2‖^2)) :=
    Real.le_sqrt_of_sq_le (hu.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (slide_cost r.1.2 p.2 _)) hC))
  exact (norm_sub_le_norm_sub_add_norm_sub q (Z p) _).trans_lt
    ((add_le_add hh le_rfl).trans_lt hr)

theorem free_early (dom : Domain Ω Γ) (hν : 0 < ν) (hb : 0 < b) (he : 0 < ε)
    (hc : IsCompact P) {Z : C(Data Ω b, Scalar Ω)}
    (h : ∀ p : Data Ω b, Gap ν b (⇑p.2) p.1 (Z p)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ p ∈ P, ∀ q, Gap ν (b-δ) (⇑p.2) p.1 q → ‖q-Z p‖ < ε := by
  let U := interior {r | early ν b ε Z r}
  have hs : P ×ˢ ({0} : Set ℝ) ⊆ U := by
    rintro ⟨p,v⟩ ⟨_,hv⟩
    change v = 0 at hv
    subst v
    exact early_near dom hν hb he p (h p)
  obtain ⟨V,W,_,hw,hV,hW,hU⟩ := generalized_tube_lemma hc isCompact_singleton isOpen_interior hs
  have ht : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [ht.eventually (hw.mem_nhds (hW (mem_singleton _))),
    ht.eventually (ge_mem_nhds (half_pos hb)),self_mem_nhdsWithin] with δ hδ hb' hd
  intro p hp q hq
  have hi := interior_subset (hU (show (p,δ) ∈ V ×ˢ W from ⟨hV hp,hδ⟩))
  change early ν b ε Z (p,δ) at hi
  simp only [early,abs_of_pos (show 0 < δ from hd),min_eq_right (show δ ≤ b/2 from hb')] at hi
  exact hi q hq

end SingleControl.Cut
