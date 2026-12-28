module
public import SingleControl.LabelBound
public import SingleControl.LastCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A short force interval immediately after an arbitrary prescribed start -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Filter MeasureTheory Set LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology
open SingleControl.Reset

variable {Ω : Set Plane} {a b ε ν : ℝ}
local notation "J" => Icc (0:ℝ) b

def headSet (a b : ℝ) (n : ℕ) := Ioo a (a + Reset.delay (b-a) n)

theorem head_subset (ha : 0 ≤ a) (hb : a < b) (n : ℕ) : headSet a b n ⊆ J :=
  Ioo_subset_Icc_self.trans (Icc_subset_Icc ha (by linarith [(delay_bounds (sub_pos.mpr hb) n).2]))

theorem head_limit (ha : 0 ≤ a) (hb : a < b) (F : Drive Ω b) :
    Tendsto (fun n => ∫ t in headSet a b n, ‖F t‖^2) atTop (𝓝 0) := by
  have hi : IntegrableOn (fun t => ‖F t‖^2) J :=
    (Lp.memLp F).integrable_norm_pow (by norm_num)
  have hn := sub_pos.mpr hb
  have had : Antitone (headSet a b) := by
    intro n m h
    exact Ioo_subset_Ioo le_rfl (add_le_add le_rfl (div_le_div_of_nonneg_left hn.le
      (by positivity : (0:ℝ) < n + 1) (by exact_mod_cast Nat.add_le_add_right h 1)))
  have he : (⋂ n, headSet a b n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have hx' := mem_iInter.mp hx
    have hd : Tendsto (Reset.delay (b-a)) atTop (𝓝 0) := by
      unfold Reset.delay
      simpa [div_eq_mul_inv] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b-a)
    obtain ⟨n,h⟩ := (hd.eventually (gt_mem_nhds (sub_pos.mpr (hx' 0).1))).exists
    linarith [(hx' n).2]
  have ht := tendsto_setIntegral_of_antitone (s := headSet a b) (fun _ => measurableSet_Ioo) had
    ⟨0,hi.mono_set (head_subset ha hb 0)⟩
  rwa [he,setIntegral_empty] at ht

theorem head_compare (ha : 0 ≤ a) (hb : a < b) (F H : Drive Ω b) (n : ℕ) :
    (∫ t in headSet a b n, ‖F t‖^2) ≤
      2 * ‖F-H‖^2 + 2 * ∫ t in headSet a b n, ‖H t‖^2 := by
  have hi (G : Drive Ω b) : IntegrableOn (fun t => ‖G t‖^2) J :=
    (Lp.memLp G).integrable_norm_pow (by norm_num)
  have hs := head_subset ha hb n
  have hi' (G : Drive Ω b) := (hi G).mono_set hs
  have he : ∀ᵐ t ∂volume.restrict (headSet a b n), (F-H) t = F t - H t :=
    ae_mono (Measure.restrict_mono hs le_rfl) (Lp.coeFn_sub F H)
  have ht := integral_mono_ae (hi' F) (((hi' (F-H)).const_mul 2).add ((hi' H).const_mul 2)) (by
    filter_upwards [he] with t ht
    simp only [Pi.add_apply,ht]
    have h := pow_le_pow_left₀ (norm_nonneg (F t)) (norm_le_norm_sub_add (F t) (H t)) 2
    nlinarith only [h,sq_nonneg (‖F t-H t‖ - ‖H t‖)])
  rw [integral_add' ((hi' (F-H)).const_mul 2) ((hi' H).const_mul 2),
    integral_const_mul,integral_const_mul] at ht
  have hsub := setIntegral_mono_set (hi (F-H)) (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall hs)
  rw [Lp.norm_sq_eq_integral_norm_sq]
  exact ht.trans (add_le_add (mul_le_mul_of_nonneg_left hsub (by norm_num)) le_rfl)

theorem compact_head (ha : 0 ≤ a) (hb : a < b) {K : Set (Drive Ω b)} (hk : IsCompact K) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ a+d ≤ b ∧ ∀ F ∈ K, (∫ t in Ioo a (a+d), ‖F t‖^2) < ε := by
  let U (G : Drive Ω b) := {F | ‖F-G‖^2 < ε/4}
  have ho (G) : IsOpen (U G) :=
    isOpen_lt ((continuous_id.sub continuous_const).norm.pow 2) continuous_const
  have cover : K ⊆ ⋃ G, U G :=
    fun x _ => mem_iUnion_of_mem x (show x ∈ U x by simp [U,hε])
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover U ho cover
  have ht : ∀ᶠ n in atTop, ∀ G : s, (∫ t in headSet a b n, ‖G.val t‖^2) < ε/4 :=
    eventually_all.mpr (fun G => (head_limit ha hb G.val).eventually (gt_mem_nhds (by positivity)))
  obtain ⟨n,hn⟩ := ht.exists
  have h := delay_bounds (sub_pos.mpr hb) n
  refine ⟨Reset.delay (b-a) n,h.1,by linarith [h.2],?_⟩
  intro F hF
  obtain ⟨G,hG⟩ := mem_iUnion.mp (hs hF)
  obtain ⟨hg,hg'⟩ := mem_iUnion.mp hG
  refine (head_compare ha hb F G n).trans_lt ?_
  have hv : (∫ t in headSet a b n, ‖G t‖^2) < ε/4 := hn ⟨G,hg⟩
  change ‖F-G‖^2 < ε/4 at hg'
  linarith


theorem short_head {P : Set (Drive Ω b)} (hν : 0 < ν) (ha : 0 ≤ a) (hb : a < b)
    (hc : IsCompact P) (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ a+δ < b ∧ ∀ F ∈ P,
      Cut.tail ν (a+δ) δ (⇑F) ≤ ε^2 ∧ Real.sqrt (Cut.tail ν (a+δ) δ (⇑F)) ≤ ε := by
  obtain ⟨d,hd,hb',h⟩ := compact_head ha hb hc (show 0 < ν*ε^2 by positivity)
  filter_upwards [Ioo_mem_nhdsGT hd] with δ hδ
  refine ⟨hδ.1,(add_lt_add_right hδ.2 a).trans_le hb',?_⟩
  intro F hF
  have ht : Cut.tail ν (a+δ) δ (⇑F) ≤ ε^2 := by
    rw [Cut.tail,mul_one,add_sub_cancel_right,← cost_eq (le_add_of_nonneg_right hδ.1.le)]
    apply (inv_mul_le_iff₀ hν).mpr
    exact (cost_mono (Ioo_subset_Ioo le_rfl (add_le_add le_rfl hδ.2.le))
      ((Lp.memLp F).mono_measure (Measure.restrict_mono_set _
        (Icc_subset_Icc ha hb')))).trans (h F hF).le
  exact ⟨ht,Real.sqrt_le_iff.mpr ⟨he.le,ht⟩⟩

end SingleControl.Reversal
