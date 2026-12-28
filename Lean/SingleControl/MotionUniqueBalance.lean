module
public import SingleControl.MotionUniqueFlux

/-!
# Exact kinetic balance between two positive times

For fixed positive times a and b extend the difference constantly past
the endpoints and extend the flux by zero. The Hilbert-space chain rule
then applies with the rotated velocity as the frozen spatial test.
-/

@[expose] public noncomputable section
namespace SingleControl.Wall.Kinetic
open LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff Topology

variable {Ω Γ : Set Plane}

variable {a b : ℝ}

private theorem cut_integral (ha : 0 < a) (hb : a ≤ b) (A : ℝ → H Ω) (u : ℝ) :
    (∫ s in (0:ℝ)..u, (Icc a b).indicator A s) =
      ∫ s in a..min (max u a) b, A s := by
  rcases le_or_gt a u with hu | hu
  · rw [max_eq_left hu,intervalIntegral.integral_of_le (ha.le.trans hu),
      intervalIntegral.integral_of_le (le_min hu hb),← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc,setIntegral_indicator measurableSet_Icc,
      Icc_inter_Icc,sup_eq_right.mpr ha.le]
  · rw [max_eq_right hu.le,min_eq_left hb,intervalIntegral.integral_same]
    rcases le_total 0 u with h | h
    · rw [intervalIntegral.integral_of_le h,← integral_Icc_eq_integral_Ioc,
        setIntegral_indicator measurableSet_Icc,Icc_inter_Icc,sup_eq_right.mpr ha.le,
        Icc_eq_empty_of_lt ((inf_le_left : u ⊓ b ≤ u).trans_lt hu),setIntegral_empty]
    · rw [intervalIntegral.integral_of_ge h,← integral_Icc_eq_integral_Ioc,
        setIntegral_indicator measurableSet_Icc,Icc_inter_Icc,sup_eq_right.mpr hu.le,
        Icc_eq_empty_of_lt ((inf_le_left : (0:ℝ) ⊓ b ≤ 0).trans_lt ha),setIntegral_empty,neg_zero]

private theorem cut_pair (ha : 0 < a) (hb : a ≤ b) (A G : ℝ → H Ω) :
    (∫ t in (0:ℝ)..b, ⟪G (min (max t a) b), (Icc a b).indicator A t⟫_ℝ) =
      ∫ t in a..b, ⟪G t,A t⟫_ℝ := by
  have he (t : ℝ) :
      ⟪G (min (max t a) b), (Icc a b).indicator A t⟫_ℝ =
        (Icc a b).indicator (fun s => ⟪G s,A s⟫_ℝ) t := by
    by_cases h : t ∈ Icc a b
    · rw [indicator_of_mem h,indicator_of_mem h,max_eq_left h.1,min_eq_left h.2]
    · rw [indicator_of_notMem h,indicator_of_notMem h,inner_zero_right]
  simp only [he]
  rw [intervalIntegral.integral_of_le (ha.le.trans hb),intervalIntegral.integral_of_le hb,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Icc,Icc_inter_Icc,sup_eq_right.mpr ha.le,inf_idem]

theorem chain (ha : 0 < a) (hb : a ≤ b) {z G A : ℝ → H Ω}
    (hz : ContinuousOn z (Icc a b)) (hg : ContinuousOn G (Icc a b))
    (hA : MemLp A 2 (volume.restrict (Icc a b)))
    (hp : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b,
      ⟪z t,z u - z a⟫_ℝ = ⟪G t,∫ s in a..u, A s⟫_ℝ) :
    ‖z b‖^2 - ‖z a‖^2 = 2 * ∫ s in a..b, ⟪G s,A s⟫_ℝ := by
  let c (u : ℝ) := min (max u a) b
  have hc (u : ℝ) : c u ∈ Icc a b := ⟨le_min (le_max_right _ _) hb,min_le_right _ _⟩
  have hz' : Continuous (z ∘ c) :=
    hz.comp_continuous ((continuous_id.max continuous_const).min continuous_const) hc
  have hg' : Continuous (G ∘ c) :=
    hg.comp_continuous ((continuous_id.max continuous_const).min continuous_const) hc
  let B := (Icc a b).indicator A
  have hB : MemLp B 2 volume := (memLp_indicator_iff_restrict measurableSet_Icc).mpr hA
  have hG : MemLp (G ∘ c) 2 (volume.restrict (Icc 0 b)) :=
    hg'.continuousOn.memLp_of_subset_isCompact isCompact_Icc measurableSet_Icc (Subset.refl _)
  have he (t : ℝ) : EnergyChain.Paired (z ∘ c) (G ∘ c) B t := by
    intro u
    have hi := hp _ (hc t) _ (hc u)
    have hj := hp _ (hc t) _ (hc t)
    simp only [Function.comp_apply,B,cut_integral ha hb,inner_sub_right]
    rw [inner_sub_right] at hi hj
    unfold c at hi hj ⊢
    linarith only [hi,hj]
  have h := EnergyChain.chain (ha.le.trans hb) hz' hB hG (Eventually.of_forall he)
  have hb' : c b = b := by simp [c,max_eq_left hb]
  have ha' : c 0 = a := by simp [c,max_eq_right ha.le,min_eq_left hb]
  simp only [Function.comp_apply,hb',ha'] at h
  exact h.trans (congrArg (2 * ·) (cut_pair ha hb A G))

end SingleControl.Wall.Kinetic

namespace SingleControl.Wall.Motion
open LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl Planar.InletProof SingleControl.Inlet
open Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ}
  {ν T : ℝ} {F : ℝ → H Ω} {α : ℝ → ℝ} (m n : Motion p φ ν T F α)

variable {P Q : ℝ → H Ω} {a b : ℝ}

theorem rotated_identity (q : TestSpace Ω) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ⟪q.val,m.vort t⟫_ℝ = ⟪testGrad Ω q,turnField Ω (m.U t)⟫_ℝ := by
  rw [← m.value t ht]
  exact neg_injective (((curl_force _ (m.curl t ht) q).symm).trans
    (MotionCurl.turn_force _ q))

/-- The scalar equation on rotated test gradients determines the increment
against every tangent solenoidal field, including non-smooth fields. -/
theorem tangent_increment (dom : Domain Ω Γ) (hp : m.Transport P)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) (ha : 0 < a) (haT : a < T)
    {v : H Ω} (hv : v ∈ Solenoidal Ω) {t : ℝ} (ht : t ∈ Icc a T) :
    ⟪v,m.U t - m.U a⟫_ℝ = ⟪turnField Ω v,∫ s in a..t, m.totalFlux P s⟫_ℝ := by
  let B := ∫ s in a..t, m.totalFlux P s
  let W := m.U t - m.U a + turnField Ω B
  have hg : GradientLimit Ω W := by
    apply dom.weakPotential
    intro q
    have he := m.flux_increment dom hp hf q ha haT ht
    rw [inner_sub_right,m.rotated_identity q ⟨ha.trans_le ht.1,ht.2⟩,
      m.rotated_identity q ⟨ha,haT.le⟩,← inner_sub_right,← map_sub,pairing_turnField] at he
    rw [show W = m.U t - m.U a + turnField Ω B from rfl,inner_add_left,turnField_inner,
      real_inner_comm (testGrad Ω q)]
    exact neg_eq_iff_add_eq_zero.mp he
  obtain ⟨q,h,k,hl⟩ := hg
  have hzero : ⟪W,v⟫_ℝ = 0 := tendsto_nhds_unique
    (hl.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v)))
    (tendsto_const_nhds.congr fun i => (hv _ (h i) (k i)).symm)
  rw [real_inner_comm] at hzero
  unfold W at hzero
  rw [inner_add_right,pairing_turnField,real_inner_comm (turnField Ω v),
    ← sub_eq_add_neg,sub_eq_zero] at hzero
  exact hzero

private theorem paired_increment (dom : Domain Ω Γ) (hp : m.Transport P) (hq : n.Transport Q)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (ha : 0 < a) (haT : a < T) (hb : b ∈ Icc a T) :
    ∀ t ∈ Icc a b, ∀ r ∈ Icc a b,
      ⟪m.U t - n.U t,(m.U r - n.U r) - (m.U a - n.U a)⟫_ℝ =
      ⟪turnField Ω (m.U t - n.U t),∫ s in a..r, m.totalFlux P s - n.totalFlux Q s⟫_ℝ := by
  intro t ht r hr
  have hv := m.tangent n (Icc_subset_Icc ha.le hb.2 ht)
  have hr' : r ∈ Icc a T := ⟨hr.1,hr.2.trans hb.2⟩
  have hi (m' : Motion p φ ν T F α) {R : ℝ → H Ω} (h : m'.Transport R) :
      IntervalIntegrable (m'.totalFlux R) volume a r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
      (IntegrableOn.mono_set ((m'.totalFlux_memLp h hf ha).integrable (by norm_num))
        (Icc_subset_Icc_right hr'.2))
  rw [sub_sub_sub_comm,inner_sub_right,m.tangent_increment dom hp hf ha haT hv hr',
    n.tangent_increment dom hq hf ha haT hv hr',
    intervalIntegral.integral_sub (hi m hp) (hi n hq),inner_sub_right]

private theorem rotated_chain (ha : 0 < a) (hb : a ≤ b) (z A : ℝ → H Ω)
    (hz : ContinuousOn z (Icc a b)) (hA : MemLp A 2 (volume.restrict (Icc a b)))
    (hp : ∀ t ∈ Icc a b, ∀ r ∈ Icc a b, ⟪z t,z r - z a⟫_ℝ =
      ⟪turnField Ω (z t),∫ s in a..r, A s⟫_ℝ) :
    ‖z b‖^2 - ‖z a‖^2 = 2 * ∫ s in a..b, ⟪turnField Ω (z s),A s⟫_ℝ :=
  Kinetic.chain (G := fun s => turnField Ω (z s)) ha hb hz
    ((turnField Ω).continuous.comp_continuousOn hz) hA hp

theorem diff_flux_memLp (hp : m.Transport P) (hq : n.Transport Q)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) (ha : 0 < a) (hb : b ≤ T) :
    MemLp (fun s => m.totalFlux P s - n.totalFlux Q s) 2 (volume.restrict (Icc a b)) :=
  ((m.totalFlux_memLp hp hf ha).sub (n.totalFlux_memLp hq hf ha)).mono_measure
    (Measure.restrict_mono_set _ (Icc_subset_Icc_right hb))

/-- Kinetic balance of the supplied motions, without an auxiliary evolution. -/
theorem kinetic_balance (dom : Domain Ω Γ) (hp : m.Transport P) (hq : n.Transport Q)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (ha : 0 < a) (haT : a < T) (hb : b ∈ Icc a T) :
    ‖m.U b - n.U b‖^2 - ‖m.U a - n.U a‖^2 =
      2 * ∫ s in a..b, ⟪turnField Ω (m.U s - n.U s),m.totalFlux P s - n.totalFlux Q s⟫_ℝ := by
  have hz : ContinuousOn (fun s => m.U s - n.U s) (Icc a b) :=
    (m.continuous.sub n.continuous).mono (Icc_subset_Icc ha.le hb.2)
  exact rotated_chain (Ω := Ω) ha hb.1 (fun t => m.U t - n.U t)
    (fun s => m.totalFlux P s - n.totalFlux Q s) hz (m.diff_flux_memLp n hp hq hf ha hb.2)
    (m.paired_increment n dom hp hq hf ha haT hb)

end SingleControl.Wall.Motion
