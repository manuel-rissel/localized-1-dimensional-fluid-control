module
public import SingleControl.SignedScale

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Realizing individual harmonic probes without assuming local saturation -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


variable {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}


variable {Z : Plane → Plane} {w : Plane → Plane}

theorem approximable_probe (hY : ProfileLift p Y) (hZ : Z ∈ probes dom p Y) (t : ℝ) :
    Approximable dom c Y p.u Z t := by
  obtain ⟨q,hq,htr,s,hs,hz⟩ := hZ
  have hw := weighted_control dom hY (Inlet.inlet_trace p) (nonzero p)
  obtain ⟨f,hf,M,_,hm⟩ := weighted_baseline hw hq
  obtain ⟨N,hN⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (Extension.field_smooth s.smooth).continuous.continuousOn
  refine ⟨M+N,?_⟩
  intro r hr
  obtain ⟨b,hb,hne⟩ := adjust p q (t/r)
  have htr' : Inlet.Trace c (p.u+(t/r+b) • q) := by
    refine ⟨p.smooth_u.add (htr.smooth.const_smul (t/r+b)),?_⟩
    intro y hy
    rw [Pi.add_apply,p.in_off _ hy,Pi.smul_apply,htr.off _ hy,smul_zero,add_zero]
  obtain ⟨g,hg,B,hB,hplay⟩ := hw _ (scalar hq _) htr' hne
  refine ⟨_,B,hB,hplay r hr,?_⟩
  intro x hx
  have he (y) (hy : y ∈ Ioo 0 c.L) :
      p.u y ^ 2 * ((t/r+b) • q) y = (t/r+b) * s.ψ (c.ξ y) := by
    rw [hs.2.1 y hy,Pi.smul_apply,smul_eq_mul]
    ring
  have h := harmonic_field dom hg hf hs.1 hs.2.2 he B x hx
  rw [neg_smul,← smul_neg,h,hz hx,add_smul,add_comm ((t/r) • _) (b • _),← add_assoc,
    smul_add,smul_smul,mul_div_cancel₀ _ hr.ne',add_sub_cancel_right,norm_smul_of_nonneg hr.le]
  apply mul_le_mul_of_nonneg_left _ hr.le
  refine (norm_add_le _ _).trans (add_le_add (hm _ hx) ?_)
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (hN _ hx)

theorem move_sub {A B : Fields} {U : Set Plane} (h : Moves A U C w) (hi : A ⊆ B) :
    Moves B U C w := by
  induction h with
  | stay h => exact .stay h
  | flow g hg t hs => exact .flow g (hi hg) t hs
  | comp _ _ hu hv => exact .comp hu hv

theorem single_probe (hY : ProfileLift p Y) (g : Extension.Flow K ψ)
    (hg : g.Z ∈ probes dom p Y)
    (hc : IsCompact C) (hi : C ⊆ closure Ω)
    (hs : ∀ x ∈ C, ∀ b, |b| ≤ |t| → g.Φ b x ∉ inlet c)
    (l : Cut.Passage Ω) (hm : MapsTo l.back l.active C) :
    Links dom c Y p.u l (through dom (disjoint_compl_left.mono_right inter_subset_right)
      l hm (.flow g (probes_sub hg) t hs)) := by
  let δ (n : ℕ) := 1/((n:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h := approximable_probe hY hg t
  let hd : Disjoint (inlet c)ᶜ (frontier Ω ∩ inlet c) :=
    disjoint_compl_left.mono_right inter_subset_right
  choose v hv ha he using fun n => h.approximate g (probes_sub hg) hd hc hi hs l hm
    (show 0 < δ n by unfold δ; positivity)
  apply Links.limit (v := through dom hd l hm (.flow g (probes_sub hg) t hs)) hv ha
  intro x hx
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (he n x hx).le) hδ)

end SingleControl.Signed
