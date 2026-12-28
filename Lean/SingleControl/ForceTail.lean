module
public import SingleControl.ResetMesh

/-! # Choosing the final interval for a compact set of body forces -/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Filter MeasureTheory Set LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] {b ε : ℝ}
local notation "J" => Ioo (0:ℝ) b
local notation "τ" => volume.restrict J

def delay (b : ℝ) (n : ℕ) := b / (n+1:ℝ)
def tailSet (b : ℝ) (n : ℕ) := Ioo (b - delay b n) b

theorem delay_bounds (hb : 0 < b) (n : ℕ) : 0 < delay b n ∧ delay b n ≤ b := by
  unfold delay
  exact ⟨by positivity,div_le_self hb.le (by simp)⟩

theorem tail_subset (hb : 0 < b) (n : ℕ) : tailSet b n ⊆ J :=
  Ioo_subset_Ioo (sub_nonneg.mpr (delay_bounds hb n).2) le_rfl

theorem tail_limit (hb : 0 < b) (F : Lp X 2 τ) :
    Tendsto (fun n => ∫ t in tailSet b n, ‖F t‖^2) atTop (𝓝 0) := by
  have hi : IntegrableOn (fun t => ‖F t‖^2) J :=
    (Lp.memLp F).integrable_norm_pow (by norm_num)
  have ha : Antitone (tailSet b) := by
    intro n m h
    exact Ioo_subset_Ioo (sub_le_sub_left (div_le_div_of_nonneg_left hb.le
      (by positivity : (0:ℝ) < n + 1) (by exact_mod_cast Nat.add_le_add_right h 1)) b) le_rfl
  have he : (⋂ n, tailSet b n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have hx' := mem_iInter.mp hx
    have hd : Tendsto (delay b) atTop (𝓝 0) := by
      unfold delay
      simpa [div_eq_mul_inv] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul b
    obtain ⟨n,hn⟩ := (hd.eventually (gt_mem_nhds (sub_pos.mpr (hx' 0).2))).exists
    linarith [(hx' n).1]
  have ht := tendsto_setIntegral_of_antitone (s := tailSet b) (fun _ => measurableSet_Ioo) ha
    ⟨0,hi.mono_set (tail_subset hb 0)⟩
  rwa [he,setIntegral_empty] at ht

theorem tail_compare (hb : 0 < b) (F H : Lp X 2 τ) (n : ℕ) :
    (∫ t in tailSet b n, ‖F t‖^2) ≤
      2 * ‖F-H‖^2 + 2 * ∫ t in tailSet b n, ‖H t‖^2 := by
  have hi (G : Lp X 2 τ) : IntegrableOn (fun t => ‖G t‖^2) J :=
    (Lp.memLp G).integrable_norm_pow (by norm_num)
  have hs := tail_subset hb n
  have hi' (G : Lp X 2 τ) := (hi G).mono_set hs
  have he : ∀ᵐ t ∂volume.restrict (tailSet b n), (F-H) t = F t - H t :=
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

/-- A single positive terminal delay works for every force in a compact
subset of the Bochner L² space. -/
theorem compact_tail (hb : 0 < b) {K : Set (Lp X 2 τ)} (hk : IsCompact K) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ b ∧ ∀ F ∈ K, (∫ t in Ioo (b-d) b, ‖F t‖^2) < ε := by
  let U (G : Lp X 2 τ) := {F | ‖F-G‖^2 < ε/4}
  have ho (G) : IsOpen (U G) :=
    isOpen_lt ((continuous_id.sub continuous_const).norm.pow 2) continuous_const
  have cover : K ⊆ ⋃ G, U G :=
    fun x _ => mem_iUnion_of_mem x (show x ∈ U x by simp [U,hε])
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover U ho cover
  have ht : ∀ᶠ n in atTop, ∀ G : s, (∫ t in tailSet b n, ‖G.val t‖^2) < ε/4 :=
    eventually_all.mpr (fun G => (tail_limit hb G.val).eventually (gt_mem_nhds (by positivity)))
  obtain ⟨n,hn⟩ := ht.exists
  refine ⟨delay b n,(delay_bounds hb n).1,(delay_bounds hb n).2,?_⟩
  intro F hF
  obtain ⟨G,hG⟩ := mem_iUnion.mp (hs hF)
  obtain ⟨hg,hg'⟩ := mem_iUnion.mp hG
  refine (tail_compare hb F G n).trans_lt ?_
  have hv : (∫ t in tailSet b n, ‖G t‖^2) < ε/4 := hn ⟨G,hg⟩
  change ‖F-G‖^2 < ε/4 at hg'
  linarith

/-- The order of all choices in the ideal reset estimate. A common delay
and mesh threshold work simultaneously for every force and trajectory
subject to the three a priori estimates. -/
theorem uniform_reset_estimate {Ω : Set Plane} {e : Scalar Ω} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {a : ℝ} (he : ∀ᵐ x ∂volume.restrict Ω, e x = a)
    (hne : e ≠ 0) (ht : 0 < b) {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    {K : Set (Lp (H Ω) 2 τ)} (hk : IsCompact K) (hε : 0 < ε) :
    ∃ d η : ℝ, 0 < d ∧ d ≤ b ∧ 0 < η ∧ ∀ δ ∈ Ioo (0:ℝ) η, ∀ F ∈ K, ∀ z G V,
      Comparison e b z G V → (∫ t, ‖G t‖ ^ 2 ∂τ) ≤ M →
      (∀ᵐ t ∂τ, ‖V t‖ ^ 2 ≤ if t < δ then M else δ*M) →
      (∀ t ∈ Ioo (b-d) b, ‖z b‖^2 ≤ ‖z t‖^2 + ν⁻¹ * ∫ s in Ioo t b, ‖F s‖^2) →
      ‖z b‖ < ε := by
  obtain ⟨d,hd,hdb,hd'⟩ := compact_tail ht hk (by positivity : 0 < ν * (ε^2/2))
  obtain ⟨η,hη,h⟩ := terminal_threshold ho hb he hne hd hdb hM hε
  refine ⟨d,η,hd,hdb,hη,?_⟩
  intro δ hδ F hF z G V hc hg hv hp
  refine h δ hδ z G V hc hg hv ?_
  intro t ht'
  have hi : IntegrableOn (fun t => ‖F t‖^2) J :=
    (Lp.memLp F).integrable_norm_pow (by norm_num)
  have hs : Ioo t b ⊆ Ioo (b-d) b := Ioo_subset_Ioo ht'.1.le le_rfl
  have hu : Ioo (b-d) b ⊆ J := Ioo_subset_Ioo (sub_nonneg.mpr hdb) le_rfl
  have hle := setIntegral_mono_set (hi.mono_set hu) (Eventually.of_forall fun _ =>
    sq_nonneg _) (Eventually.of_forall hs)
  exact (hp t ht').trans (add_le_add le_rfl ((inv_mul_le_iff₀ hν).mpr (hle.trans (hd' F hF).le)))

end SingleControl.Reset
