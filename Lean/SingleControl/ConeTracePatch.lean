module
public import SingleControl.ConeTraceEstimate
public import Boundary.SmoothCutoff

/-! # A bound on the trace of a velocity in a single wall chart -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {u : Plane → Vec} {Y : Plane → Plane}
  {c : Chart Ω Γ} {j : H1 Ω} {M : ℝ}

/-- The ambient gradient multiplied by minus one is the unit outward
normal at every point of the chart. -/
theorem outward (h : Domain Ω Γ) (c : Chart Ω Γ) :
    ∃ Y : Plane → Plane, ContDiff ℝ ∞ Y ∧
      ∀ y ∈ Ioo (0:ℝ) 5, Transit.dot (c.n y 0,c.n y 1) (Y (c.ξ y)) =
        c.rate y / c.rate y := by
  obtain ⟨D⟩ := h.wall_depth c
  let Y : Plane → Plane := fun z => vectorEquiv.symm (-gradient D.depth z)
  refine ⟨Y,vectorEquiv.symm.contDiff.comp (smooth_gradient D.smooth).neg,?_⟩
  intro y hy
  have hn := congrArg (· ^ 2) (c.norm_normal hy)
  simp [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two] at hn
  unfold Y
  rw [div_self (c.rate_pos y).ne',D.normal y hy,neg_neg,vectorEquiv_symm_apply]
  change c.n y 0 * c.n y 0 + c.n y 1 * c.n y 1 = 1
  simpa only [← sq] using hn

/-- A nonnegative weight, equal to one on a neighborhood, that gives a
uniform trace bound on the entire open interval. -/
def PatchBound (c : Chart Ω Γ) (s : Set Plane) : Prop :=
  ∃ (a : Plane → ℝ) (M : ℝ), Continuous a ∧ (∀ z, 0 ≤ a z) ∧
    (∀ z ∈ s, 1 ≤ a z) ∧ 0 ≤ M ∧
    ∀ (j : H1 Ω) (u : Plane → Vec), ContDiff ℝ ∞ u →
      ⇑(j.val 0) =ᵐ[volume.restrict Ω] u →
      (∫ y in Ioo (0:ℝ) 5, a (c.ξ y) * ‖u (c.ξ y)‖^2 * c.rate y) ≤ M * ‖j‖^2

theorem one_patch (h : Domain Ω Γ)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 5) : ∃ s ∈ 𝓝 (c.ξ y), PatchBound c s := by
  obtain ⟨p,hp,he⟩ := Green.arc_patch ht hy
  obtain ⟨s,hs,hi,hsub,hk⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton p.openU (singleton_subset_iff.mpr hp)
  obtain ⟨a,ha,hk',hs',ha',_⟩ := smooth_restriction hk p.openU hsub
    (f := fun _ => 1) contDiffOn_const
  obtain ⟨Y,hY,hf⟩ := outward h c
  let b : Plane → ℝ := fun x => (a x)^2
  have hb : ContDiff ℝ ∞ b := ha.pow 2
  obtain ⟨M,hM,hu⟩ := div_integral_bound h (hb.smul hY)
  refine ⟨s,hs.mem_nhds (singleton_subset_iff.mp hi),b,M,hb.continuous,
    fun _ => sq_nonneg _,?_,hM,?_⟩
  · intro z hz
    simp only [b,ha' (subset_closure hz),one_pow,le_refl]
  intro j u hv hv'
  let q : Plane → ℝ := fun z => b z * ‖u z‖^2
  have hq : ContDiff ℝ ∞ q := hb.mul (hv.norm_sq ℝ)
  have hqs : tsupport q ⊆ tsupport a := by
    apply closure_mono
    exact fun x hx hx' => hx (by simp [q,b,hx'])
  have hqk : HasCompactSupport q :=
    hk'.isCompact.of_isClosed_subset (isClosed_tsupport _) hqs
  have e := (p.transport h.isOpen (hq.smul hY) hqk.smul_right
    ((tsupport_smul_subset_left q Y).trans (hqs.trans hs'))).trans
    (p.arc_flux ht he hf (hqs.trans hs'))
  have eq : (fun z => q z • Y z) = fun z => ‖u z‖^2 • (b z • Y z) :=
    funext fun z => by rw [smul_smul,mul_comm]
  rw [← show (∫ x in Ω, Green.div (fun z => q z • Y z) x) =
    ∫ y in Ioo (0:ℝ) 5, b (c.ξ y) * ‖u (c.ξ y)‖^2 * c.rate y from e,eq]
  exact hu j u hv hv'

private theorem patch_integrable (hc : ContinuousOn c.ξ (Icc 0 5))
    {a : Plane → ℝ} (ha : Continuous a) (hu : Continuous u) :
    IntegrableOn (fun y => a (c.ξ y) * ‖u (c.ξ y)‖^2 * c.rate y) (Ioo (0:ℝ) 5) :=
  ((((ha.comp_continuousOn hc).mul ((hu.comp_continuousOn hc).norm.pow 2)).mul
    c.rate_smooth.continuous.continuousOn).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self

theorem patches (h : Domain Ω Γ)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    (hc : ContinuousOn c.ξ (Icc 0 5)) : PatchBound c (c.ξ '' Icc (1:ℝ) 4) := by
  apply c.compact_subarc.induction_on (p := PatchBound c)
  · exact ⟨0,0,continuous_const,fun _ => le_rfl,by simp,le_rfl,by simp⟩
  · rintro s t hst ⟨a,M,ha,h₀,h₁,hM,hb⟩
    exact ⟨a,M,ha,h₀,fun z hz => h₁ z (hst hz),hM,hb⟩
  · rintro s t ⟨a,M,ha,h₀,h₁,hM,ha'⟩ ⟨b,N,hb,h₂,h₃,hN,hb'⟩
    refine ⟨a+b,M+N,ha.add hb,fun z => add_nonneg (h₀ z) (h₂ z),?_,add_nonneg hM hN,?_⟩
    · rintro z (hz|hz)
      · exact (h₁ _ hz).trans (le_add_of_nonneg_right (h₂ z))
      · exact (h₃ _ hz).trans (le_add_of_nonneg_left (h₀ z))
    intro j u hu he
    simp only [Pi.add_apply,add_mul]
    rw [integral_add (patch_integrable hc ha hu.continuous)
      (patch_integrable hc hb hu.continuous)]
    exact add_le_add (ha' j u hu he) (hb' j u hu he)
  · rintro x ⟨y,hy,rfl⟩
    obtain ⟨s,hs,hp⟩ := one_patch h ht
      (Icc_subset_Ioo (by norm_num : (0:ℝ) < 1) (by norm_num : (4:ℝ) < 5) hy)
    exact ⟨s,mem_nhdsWithin_of_mem_nhds hs,hp⟩

/-- The trace estimate in unweighted labels. The lower speed bound
only enters the constant. -/
theorem chart_trace (h : Domain Ω Γ)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    (hc : ContinuousOn c.ξ (Icc 0 5)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j : H1 Ω) (u : Plane → Vec), ContDiff ℝ ∞ u →
        ⇑(j.val 0) =ᵐ[volume.restrict Ω] u →
        (∫ y in Icc (1:ℝ) 4, ‖u (c.ξ y)‖^2) ≤ C * ‖j‖^2 := by
  obtain ⟨a,M,ha,h₀,h₁,hM,hb⟩ := patches h ht hc
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (1:ℝ) ≤ 4)) c.rate_smooth.continuous.continuousOn
  refine ⟨M/c.rate y,div_nonneg hM (c.rate_pos _).le,?_⟩
  intro j u hu he
  rw [div_mul_eq_mul_div,le_div_iff₀' (c.rate_pos y),← integral_const_mul]
  have hi := patch_integrable hc ha hu.continuous
  have hs := Icc_subset_Ioo (by norm_num : (0:ℝ) < 1) (by norm_num : (4:ℝ) < 5)
  refine le_trans ?_ ((setIntegral_mono_set hi
    (Eventually.of_forall fun z => mul_nonneg (mul_nonneg (h₀ _) (sq_nonneg _))
      (c.rate_pos z).le) (Eventually.of_forall hs)).trans (hb j u hu he))
  have hv : ContinuousOn (fun z => c.rate y * ‖u (c.ξ z)‖^2) (Icc 0 5) :=
    continuousOn_const.mul ((hu.continuous.comp_continuousOn hc).norm.pow 2)
  apply setIntegral_mono_on ((hv.mono (hs.trans Ioo_subset_Icc_self)).integrableOn_compact
    isCompact_Icc) (hi.mono_set hs) measurableSet_Icc
  intro z hz
  rw [mul_comm (c.rate y)]
  exact mul_le_mul (le_mul_of_one_le_left (sq_nonneg _) (h₁ _ (mem_image_of_mem _ hz)))
    (hy hz) (c.rate_pos _).le (mul_nonneg (h₀ _) (sq_nonneg _))
end SingleControl.Cone.Rough
