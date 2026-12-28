module
public import Boundary.TimeTrace
public import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Time increments from compactly supported tests

Multiply the test recovering the initial trace by a fixed cutoff near
the right endpoint. Apply the trace formula first at the initial time
and then at an intermediate time. The terms in the cutoff region cancel
by subtraction. Continuity recovers the last endpoint.
-/

@[expose] public section
namespace LocalizedBoundary
open Set MeasureTheory Filter Free
open scoped Topology ContDiff

variable {a b : ℝ} {q g : ℝ → ℝ}

/-- The product vanishes on a neighborhood of each endpoint. -/
private theorem inner_support {s ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    tsupport (cutoff b ε * initialCutoff s b δ) ⊆ Ioo s b := by
  refine Subset.trans (b := Icc (s+δ) (b-ε)) (closure_minimal ?_ isClosed_Icc) ?_
  · intro x hx
    change cutoff b ε x * initialCutoff s b δ x ≠ 0 at hx
    constructor
    · by_contra! hn
      have hz : initialCutoff s b δ x = 0 := Real.smoothTransition.zero_of_nonpos
        (sub_nonpos.mpr ((div_le_iff₀ hδ).mpr (by linarith)))
      exact hx (by rw [hz,mul_zero])
    · by_contra! hn
      have hz : cutoff b ε x = 0 := Real.smoothTransition.zero_of_nonpos
        (sub_nonpos.mpr ((div_le_iff₀ hε).mpr (by linarith)))
      exact hx (by rw [hz,zero_mul])
  · exact fun _ hx => ⟨(lt_add_of_pos_right _ hδ).trans_le hx.1,
      hx.2.trans_lt (sub_lt_self _ hε)⟩

private theorem truncated_trace (hc : ContinuousOn q (Icc a b)) (hi : IntegrableOn g (Icc a b))
    (he : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioo a b →
      (∫ t in Ioo a b, deriv χ t * q t + χ t * g t) = 0)
    {ε s : ℝ} (hε : 0 < ε) (hs : s ∈ Ico a b) :
    (∫ t in s..b, deriv (cutoff b ε) t * q t + cutoff b ε t * g t) =
      -(cutoff b ε s * q s) := by
  have sub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
  have hη := cutoff_smooth b ε
  have hj : IntegrableOn (fun t => deriv (cutoff b ε) t * q t + cutoff b ε t * g t)
      (Icc s b) :=
    (((hη.continuous_deriv (by simp)).continuousOn.mul (hc.mono sub)).integrableOn_Icc).add
      (IntegrableOn.continuousOn_mul hη.continuous.continuousOn (hi.mono_set sub) isCompact_Icc)
  rw [intervalIntegral.integral_of_le hs.2.le,integral_Ioc_eq_integral_Ioo]
  refine initial_trace (q := fun t => -(cutoff b ε t * q t)) hs.2 hj
    (hη.continuous.continuousOn.mul (hc.mono sub)).neg ?_
  intro δ hδ
  let χ := cutoff b ε * initialCutoff s b δ
  have hχ : tsupport χ ⊆ Ioo s b := inner_support hε hδ
  have hk : HasCompactSupport χ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hχ.trans Ioo_subset_Icc_self)
  have hd := initialCutoff_smooth s b δ
  have hm := he χ (hη.mul hd) hk (hχ.trans (Ioo_subset_Ioo_left hs.1))
  have hz (t : ℝ) (ht : t ∉ Ioo s b) : deriv χ t * q t + χ t * g t = 0 := by
    have hn : t ∉ tsupport χ := fun h => ht (hχ h)
    rw [deriv_of_notMem_tsupport hn,image_eq_zero_of_notMem_tsupport hn,zero_mul,zero_mul,add_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht =>
    hz t (fun h => ht (Ioo_subset_Ioo_left hs.1 h))),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz] at hm
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_)) hm
  unfold χ
  rw [deriv_mul (hη.differentiable (by simp) t) (hd.differentiable (by simp) t),Pi.mul_apply]
  ring

theorem time_increment (hab : a < b) (hc : ContinuousOn q (Icc a b))
    (hi : IntegrableOn g (Icc a b))
    (he : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioo a b →
      (∫ t in Ioo a b, deriv χ t * q t + χ t * g t) = 0) :
    ∀ t ∈ Icc a b, q t - q a = ∫ s in a..t, g s := by
  have hp : ContinuousOn (fun t => ∫ s in a..t, g s) (Icc a b) := by
    rw [← uIcc_of_le hab.le] at hi ⊢
    exact intervalIntegral.continuousOn_primitive_interval hi
  have hclosed := isClosed_Icc.isClosed_eq (hc.sub (continuousOn_const (c := q a))) hp
  suffices Ico a b ⊆ {t | t ∈ Icc a b ∧ q t - q a = ∫ s in a..t, g s} by
    have hall := closure_minimal this hclosed
    rw [closure_Ico hab.ne] at hall
    exact fun _ ht => (hall ht).2
  intro t ht
  refine ⟨Ico_subset_Icc_self ht,?_⟩
  obtain ⟨hat,htb⟩ := ht
  let ε := (b-t)/3
  have hε : 0 < ε := by unfold ε; linarith
  have hlt : t < b - 2*ε := by unfold ε; linarith
  let G (x : ℝ) := deriv (cutoff b ε) x * q x + cutoff b ε x * g x
  have hη := cutoff_smooth b ε
  have hG : IntegrableOn G (Icc a b) :=
    (((hη.continuous_deriv (by simp)).continuousOn.mul hc).integrableOn_Icc).add
      (IntegrableOn.continuousOn_mul hη.continuous.continuousOn hi isCompact_Icc)
  have ha := truncated_trace hc hi he hε (show a ∈ Ico a b from ⟨le_rfl,hab⟩)
  have ht := truncated_trace hc hi he hε (show t ∈ Ico a b from ⟨hat,htb⟩)
  rw [cutoff_one hε (hat.trans hlt.le),one_mul] at ha
  rw [cutoff_one hε hlt.le,one_mul] at ht
  have heq : (∫ s in a..t, G s) = ∫ s in a..t, g s := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hat]
    intro x hx
    have hloc : cutoff b ε =ᶠ[𝓝 x] fun _ => 1 :=
      (eventually_lt_nhds (hx.2.trans_lt hlt)).mono fun _ h => cutoff_one hε h.le
    simp [G,hloc.deriv_eq,hloc.eq_of_nhds]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hat).mpr
      (hG.mono_set (Icc_subset_Icc_right htb.le)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le htb.le).mpr
      (hG.mono_set (Icc_subset_Icc_left hat)))
  change (∫ x in a..b, G x) = _ at ha
  change (∫ x in t..b, G x) = _ at ht
  rw [ha,ht,heq] at hadj
  linarith only [hadj]

end LocalizedBoundary
