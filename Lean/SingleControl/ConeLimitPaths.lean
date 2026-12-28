module
public import SingleControl.ConeModal

/-! # Closing the graph of the variational equation -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 330000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

variable {f : ℕ → Load Ω T} {u : ℕ → V Ω T} {E : ℝ}

theorem mode_limit (h : Domain Ω Γ) (m : DirichletModes Ω)
    (l : VelocityInterpolation Ω K) (ν : ℝ)
    (hf : Tendsto f atTop (𝓝 F)) (hu : Tendsto u atTop (𝓝 w))
    (he : ∀ n, ∀ᵐ t ∂time T, ‖val Ω (u n t)‖ ≤ E)
    (hw : ∀ᵐ t ∂time T, ‖val Ω (w t)‖ ≤ E)
    (i : m.ι) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => h.coeff m x (rhs l ν (u n) (f n)) i t)
      (Ultrafilter.of (atTop : Filter ℕ))
      (𝓝 (h.coeff m x (rhs l ν w F) i t)) := by
  let A := (val Ω).compLpL 2 (time T)
  let D := (curl Ω).compLpL 2 (time T)
  let W := Ultrafilter.of (atTop : Filter ℕ)
  have hW : (W : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hd : Tendsto (fun n => D (u n)) atTop (𝓝 (D w)) :=
    (D.continuous.tendsto _).comp hu
  obtain ⟨R,hR'⟩ := hd.norm.bddAbove_range
  have hR (n) : ‖D (u n)‖ ≤ R := hR' (mem_range_self n)
  have hstress := fun j => l.stress_limit j u w he hw hR ((A.continuous.tendsto _).comp hu)
  have hm := h.mode_rhs_limit m l ν 0 u w he hw W hW
    (fun L => ((L.continuous.tendsto _).comp hu).mono_left hW) hstress i t ht
  obtain ⟨L,hL⟩ := interval_functional ht
  let Q := evaluate (T := T) (h.modeJet m i)
  have hg : Tendsto (fun n => L (Q (f n))) W (𝓝 (L (Q F))) :=
    ((L.continuous.comp Q.continuous).tendsto _ |>.comp hf).mono_left hW
  simp only [hL] at hg
  have h₁ (n) := rhs_integral h m l ν (f n) (u n) (he n) i ht
  simp only [Domain.coeff,h₁,rhs_integral h m l ν F w hw i ht]
  exact (hm.add hg).const_add _

theorem from_modes (h : Domain Ω Γ) (m : DirichletModes Ω)
    (hT : 0 ≤ T) (hx : x ∈ Solenoidal Ω)
    (hd : MemLp (rhs l ν w F) 2 (time T))
    (hm : ∀ i : m.ι, ∀ᵐ t ∂time T, ⟪(m.velocity i).val,val Ω (w t)⟫_ℝ =
      h.coeff m x (rhs l ν w F) i t) : ∃ U, Path l ν x w F U := by
  let D := rhs l ν w F
  obtain ⟨Z,hc,hz,ht,ha,he',_⟩ := h.continuous_velocity m x hx w D
    hd (Lp.memLp w) hT hm
  exact ⟨Z,hc,hz,ht,ha,fun t ht' => h.integrated_all_tests m x Z D ht' hd (he' t ht')⟩

theorem limit_mode (h : Domain Ω Γ) (m : DirichletModes Ω)
    (hf : Tendsto f atTop (𝓝 F)) (hu : Tendsto u atTop (𝓝 w))
    (ha : ∀ᵐ t ∂time T, Tendsto (fun n => u n t) atTop (𝓝 (w t)))
    (he : ∀ n, ∀ᵐ t ∂time T, ‖val Ω (u n t)‖ ≤ E)
    (hw : ∀ᵐ t ∂time T, ‖val Ω (w t)‖ ≤ E)
    (hs : ∀ n, ∃ U, Path l ν x (u n) (f n) U) (i : m.ι) :
    ∀ᵐ t ∂time T, ⟪(m.velocity i).val,val Ω (w t)⟫_ℝ = h.coeff m x (rhs l ν w F) i t := by
  choose Z hz using hs
  filter_upwards [ha,ae_all_iff.mpr (fun n => (hz n).agrees),
    ae_restrict_mem measurableSet_Icc] with t ht hz' ht'
  have h₁ := mode_limit (x := x) h m l ν hf hu he hw i ht'
  let J := (innerSL ℝ (m.velocity i).val).comp (val Ω)
  have h₂ := (J.continuous.tendsto (w t)).comp ht
  apply tendsto_nhds_unique_of_eventuallyEq
    (h₂.mono_left (Ultrafilter.of_le (atTop : Filter ℕ))) h₁
  filter_upwards with n
  change ⟪(m.velocity i).val,val Ω (u n t)⟫_ℝ =
    h.coeff m x (rhs l ν (u n) (f n)) i t
  rw [← hz' n,Domain.coeff,← h.modeJet_val]
  exact (hz n).equation t ht' _

theorem closed_ae (h : Domain Ω Γ) (hT : 0 ≤ T) (hx : x ∈ Solenoidal Ω)
    (hf : Tendsto f atTop (𝓝 F)) (hu : Tendsto u atTop (𝓝 w))
    (ha : ∀ᵐ t ∂time T, Tendsto (fun n => u n t) atTop (𝓝 (w t)))
    (he : ∀ n, ∀ᵐ t ∂time T, ‖val Ω (u n t)‖ ≤ E)
    (hs : ∀ n, ∃ U, Path l ν x (u n) (f n) U) :
    ∃ U, Path l ν x w F U := by
  obtain ⟨m⟩ := dirichlet_modes h.isOpen h.bounded
  have hw : ∀ᵐ t ∂time T, ‖val Ω (w t)‖ ≤ E := by
    filter_upwards [ha,ae_all_iff.mpr he] with t ht he'
    exact le_of_tendsto (((val Ω).continuous.tendsto _).comp ht).norm
      (Eventually.of_forall he')
  have hd : MemLp (rhs l ν w F) 2 (time T) := by
    apply MemLp.add _ (Lp.memLp F)
    exact velocityRHS_memLp l ν (Lp.memLp w) MemLp.zero hw
  exact from_modes h m hT hx hd (limit_mode h m hf hu ha he hw hs)

/-- A bounded sequence of energy solutions is closed under strong
convergence of the loads and the strong trajectories. -/
theorem closed (h : Domain Ω Γ) (hT : 0 ≤ T) (hx : x ∈ Solenoidal Ω)
    (hf : Tendsto f atTop (𝓝 F)) (hu : Tendsto u atTop (𝓝 w))
    (he : ∀ n, ∀ᵐ t ∂time T, ‖val Ω (u n t)‖ ≤ E)
    (hs : ∀ n, ∃ U, Path l ν x (u n) (f n) U) :
    ∃ U, Path l ν x w F U := by
  obtain ⟨σ,hσ,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  exact closed_ae h hT hx (hf.comp hσ.tendsto_atTop) (hu.comp hσ.tendsto_atTop) ha
    (fun n => he (σ n)) (fun n => hs (σ n))

end SingleControl.Cone.Rough
