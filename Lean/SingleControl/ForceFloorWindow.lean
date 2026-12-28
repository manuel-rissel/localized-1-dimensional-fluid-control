module
public import SingleControl.ForceFloorUnique
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Restriction and time translation of a physical wall trajectory -/

@[expose] public noncomputable section
namespace SingleControl.ForceFloor
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}
open Planar.ArcControl
open scoped ContDiff
variable {c : Arcs Ω Γ} {p : Densities c} {φ α : ℝ → ℝ} {F G : ℝ → H Ω}
  {x : H Ω} {s b t : ℝ}

theorem window_preserving (s a b : ℝ) :
    MeasurePreserving (fun t => s+t) (volume.restrict (Ioo a b))
      (volume.restrict (Ioo (s+a) (s+b))) := by
  have h : (fun t => s+t) ⁻¹' Ioo (s+a) (s+b) = Ioo a b := by
    ext t
    simp only [mem_preimage,mem_Ioo,add_lt_add_iff_left]
  rw [← h]
  exact (measurePreserving_add_left volume s).restrict_preimage measurableSet_Ioo

theorem window_zero (s b : ℝ) :
    MeasurePreserving (fun t => s+t) (volume.restrict (Ioo 0 b))
      (volume.restrict (Ioo s (s+b))) := by
  simpa only [add_zero] using window_preserving s 0 b

theorem momentum_window {U : ℝ → H Ω} {u : ℝ → H1 Ω}
    (h : Momentum ν T U u F) (hs : 0 ≤ s) (hb : 0 ≤ b) (he : s+b ≤ T)
    (hG : ∀ t ∈ Icc 0 b, G t = F (s+t)) :
    Momentum ν b (fun t => U (s+t)) (fun t => u (s+t)) G := by
  intro φ hφ hk hsφ hd χ hχ hc hχs
  let ψ := fun t => χ (t-s)
  have hψ : ContDiff ℝ ∞ ψ := hχ.comp (contDiff_id.sub contDiff_const)
  have hψk : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.subRight s)
  have hψs : tsupport ψ ⊆ Ioo s (s+b) := by
    intro t ht
    obtain ⟨hl,hr⟩ := hχs (show t-s ∈ tsupport χ from
      tsupport_comp_subset_preimage χ (continuous_id.sub continuous_const) ht)
    constructor <;> linarith
  have hsub : Ioo s (s+b) ⊆ Ioo 0 T := Ioo_subset_Ioo hs he
  obtain ⟨hr,hi,hm⟩ := h φ hφ hk hsφ hd ψ hψ hψk (hψs.trans hsub)
  let R t := Spatial.residual ν (U t) (u t) (F t) φ ψ t
  let r t := Spatial.residual ν (U (s+t)) (u (s+t)) (G t) φ χ t
  have heq (t : ℝ) (ht : t ∈ Ioo 0 b) : R (s+t) = r t := by
    funext x
    simp only [R,r,Spatial.residual,ψ,deriv_comp_sub_const,add_sub_cancel_left,
      hG t (Ioo_subset_Icc_self ht)]
  have hz (t : ℝ) (ht : t ∉ Ioo s (s+b)) : (∫ x in Ω, R t x) = 0 := by
    have ho := image_eq_zero_of_notMem_tsupport (mt (@hψs t) ht)
    have hw := image_eq_zero_of_notMem_tsupport
      (fun h => ht (hψs (tsupport_deriv_subset h)))
    simp [R,Spatial.residual,ho,hw]
  have hp := window_zero s b
  constructor
  · filter_upwards [hp.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset hsub hr),
      ae_restrict_mem measurableSet_Ioo] with t ht ht'
    change IntegrableOn (r t) Ω
    rw [← heq t ht']
    exact ht
  constructor
  · refine (hp.integrable_comp_of_integrable (hi.mono_set hsub)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact congrArg (fun g => ∫ x in Ω, g x) (heq t ht)
  · change (∫ t in Ioo 0 b, ∫ x in Ω, r t x) = 0
    change (∫ t in Ioo 0 T, ∫ x in Ω, R t x) = 0 at hm
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => hz t (mt (@hsub t) ht)),← setIntegral_eq_integral_of_forall_compl_eq_zero hz] at hm
    rw [← setIntegral_congr_fun measurableSet_Ioo
      (show EqOn (fun t => ∫ x in Ω, R (s+t) x) (fun t => ∫ x in Ω, r t x) (Ioo 0 b)
        from fun t ht => congrArg (fun g => ∫ x in Ω, g x) (heq t ht)),
      ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hb,
      intervalIntegral.integral_comp_add_left (fun t => ∫ x in Ω, R t x),add_zero,
      intervalIntegral.integral_of_le (le_add_of_nonneg_right hb),integral_Ioc_eq_integral_Ioo,hm]

theorem window (m : Wall.Motion p φ ν T F α) {β : ℝ → ℝ}
    (hs : 0 ≤ s) (hb : 0 ≤ b) (he : s+b ≤ T)
    (hG : ∀ t ∈ Icc 0 b, G t = F (s+t)) (hβ : ∀ t ∈ Icc 0 b, β t = α (s+t)) :
    ∃ n : Wall.Motion p φ ν b G β, n.U = fun t => m.U (s+t) := by
  have hcc : MapsTo (fun t => s+t) (Icc 0 b) (Icc 0 T) :=
    fun _ ht => ⟨add_nonneg hs ht.1,(add_le_add_right ht.2 s).trans he⟩
  have hoc : MapsTo (fun t => s+t) (Ioc 0 b) (Ioc 0 T) :=
    fun _ ht => ⟨add_pos_of_nonneg_of_pos hs ht.1,(add_le_add_right ht.2 s).trans he⟩
  have hsub : Ioo s (s+b) ⊆ Ioo 0 T := Ioo_subset_Ioo hs he
  refine ⟨⟨fun t => m.U (s+t),fun t => m.u (s+t),fun t => m.vort (s+t),
    fun i t => m.Dvort i (s+t),m.continuous.comp (continuous_const.add continuous_id).continuousOn hcc,
    (m.energy.mono_measure (Measure.restrict_mono_set _ hsub)).comp_measurePreserving
      (window_zero s b),fun _ ht => m.value _ (hoc ht),fun _ ht => m.curl _ (hoc ht),
    m.curl_continuous.comp (continuous_const.add continuous_id).continuousOn hoc,?_,
    momentum_window m.momentum hs hb he hG,?_,?_⟩,rfl⟩
  · intro a ha i
    exact ((m.curl_energy _ (add_pos_of_nonneg_of_pos hs ha) i).mono_measure
      (Measure.restrict_mono_set _ (Ioo_subset_Ioo_right he))).comp_measurePreserving
      (window_preserving s a b)
  · intro t ht ψ hψ hk
    rw [hβ t ht]
    exact m.normal _ (hcc ht) ψ hψ hk
  · filter_upwards [(window_zero s b).quasiMeasurePreserving.ae
      (ae_restrict_of_ae_restrict_of_subset hsub m.vorticity),ae_restrict_mem measurableSet_Ioo]
      with t ht hm
    rw [hβ _ (Ioo_subset_Icc_self hm)]
    exact ht

end SingleControl.ForceFloor
