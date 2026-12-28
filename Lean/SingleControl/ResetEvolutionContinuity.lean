module
public import SingleControl.ResetEvolutionStability

/-! # Strong free endpoints on prescribed subintervals -/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
variable {Ω Γ : Set Plane} {ν a b s t δ M : ℝ} {q e : Scalar Ω} {F : ℝ → H Ω}
  {z : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B : Scalar Ω →L[ℝ] H Ω}


variable {T : ℝ} {x : Solenoidal Ω} {f g : Drive Ω T}

abbrev Data (Ω : Set Plane) (T : ℝ) := Solenoidal Ω × Drive Ω T

/-- Vorticity read at the end of a positive free interval. -/
def Gap (ν δ : ℝ) (F : ℝ → H Ω) (x : Solenoidal Ω) (q : Scalar Ω) : Prop :=
  ∃ p : EnergyVelocity Ω ν δ x.val F, ∃ v : X Ω, val Ω v = p.U δ ∧ curl Ω v = q

theorem gap_exists (dom : Domain Ω Γ) (hν : 0 < ν) (hd : 0 < δ)
    (hf : MemLp F 2 (volume.restrict (Icc 0 δ))) (x : Solenoidal Ω) :
    ∃ q, Gap ν δ F x q := by
  obtain ⟨p⟩ := dom.exists_energy_velocity hd hν x.val x.property F hf
  obtain ⟨w⟩ := p.positive dom (dom.strong_evolution hν) hf (right_mem_Ioc.mpr hd)
  obtain ⟨v,hv⟩ := w.strong δ (right_mem_Icc.mpr le_rfl)
  exact ⟨_,p,v,hv,rfl⟩

theorem Gap.unique (h : Gap ν δ F x q) (h' : Gap ν δ F x e)
    (dom : Domain Ω Γ) (hν : 0 < ν) (hd : 0 < δ)
    (hf : MemLp F 2 (volume.restrict (Icc 0 δ))) : q = e := by
  obtain ⟨p,v,hv,rfl⟩ := h
  obtain ⟨p',w,hw,rfl⟩ := h'
  obtain ⟨C,_,hC⟩ := strong_endpoint p' dom hν hd hf
  have hh := hC hf p v w hv hw
  simp only [penalty,cost,sub_self,Pi.zero_apply,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    integral_zero,add_zero,mul_zero] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_sq_le_sq
    (hh.trans_eq (by norm_num : (0:ℝ) = 0^2)) le_rfl) (norm_nonneg _)))

theorem free_continuous (dom : Domain Ω Γ) (hν : 0 < ν) (hd : 0 < δ)
    (L : Drive Ω T → ℝ → H Ω)
    (hL : ∀ f, MemLp (L f) 2 (volume.restrict (Icc 0 δ)))
    (hC : ∀ f g, cost (L f - L g) 0 δ ≤ ‖f-g‖^2) :
    ∃ S : C(Data Ω T, Scalar Ω), ∀ p, Gap ν δ (L p.2) p.1 (S p) := by
  choose S hS using fun p : Data Ω T => gap_exists dom hν hd (hL p.2) p.1
  refine ⟨⟨S,?_⟩,hS⟩
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨u,v,hv,hq⟩ := hS p
  obtain ⟨C,hpos,h⟩ := strong_endpoint u dom hν hd (hL p.2)
  let W (r : Data Ω T) := C * (‖r.1-p.1‖^2 + ‖r.2-p.2‖^2)
  have hw : Continuous W := continuous_const.mul
    (((continuous_fst.sub continuous_const).norm.pow 2).add
      ((continuous_snd.sub continuous_const).norm.pow 2))
  have hz : Tendsto (fun r => Real.sqrt (W r)) (𝓝 p) (𝓝 0) := by
    simpa [W] using (hw.tendsto p).sqrt
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun _ => dist_nonneg) (fun r => ?_)
  obtain ⟨p',v',hv',hq'⟩ := hS r
  rw [dist_eq_norm,← hq',← hq]
  exact Real.le_sqrt_of_sq_le ((h (hL r.2) p' v' v hv' hv).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hC r.2 p.2)) hpos))

theorem force_difference (f g : Drive Ω T) :
    cost (⇑f - ⇑g) 0 T = ‖f-g‖^2 := by
  rw [← full_cost (f-g)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (Lp.coeFn_sub f g)]
    with r hr
  rw [hr]

theorem initial_continuous (dom : Domain Ω Γ) (hν : 0 < ν) (ha : 0 < a) (haT : a ≤ T) :
    ∃ S : C(Data Ω T, Scalar Ω), ∀ p : Data Ω T, Gap ν a (⇑p.2) p.1 (S p) := by
  refine free_continuous dom hν ha (fun f : Drive Ω T => ⇑f)
    (fun f => (Lp.memLp f).mono_measure (Measure.restrict_mono_set _
      (Icc_subset_Icc_right haT))) ?_
  exact fun f g => (cost_mono (Ioo_subset_Ioo_right haT)
    ((Lp.memLp f).sub (Lp.memLp g))).trans_eq (force_difference f g)

theorem shifted_continuous (dom : Domain Ω Γ) (hν : 0 < ν) (hd : 0 < δ)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (ht : a+(s+δ) ≤ T) :
    ∃ S : C(Data Ω T, Scalar Ω),
      ∀ p, Gap ν δ (fun t => p.2 (a+(s+t))) p.1 (S p) := by
  refine free_continuous dom hν hd (fun f : Drive Ω T => fun t => f (a+(s+t))) ?_ ?_
  · intro f
    have hf := Planar.Interior.Passage.shift_force (add_nonneg ha hs)
      (le_add_of_nonneg_right hd.le) (show a+s+δ ≤ T from by rwa [add_assoc]) (Lp.memLp f)
    rw [add_sub_cancel_left] at hf
    simpa only [add_assoc] using hf
  · intro f g
    change cost (fun t => (⇑f-⇑g) (a+(s+t))) 0 δ ≤ _
    rw [show (fun t => (⇑f-⇑g) (a+(s+t))) = fun t => (⇑f-⇑g) (a+s+t) by simp only [add_assoc],
      cost_shift _ (a+s) hd.le,add_zero,add_assoc]
    exact (cost_mono (Ioo_subset_Ioo (add_nonneg ha hs) ht)
      ((Lp.memLp f).sub (Lp.memLp g))).trans_eq (force_difference f g)

end SingleControl.Reset
