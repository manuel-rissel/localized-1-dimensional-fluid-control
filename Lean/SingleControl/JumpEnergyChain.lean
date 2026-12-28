module
public import SingleControl.JumpEnergyBounded

/-! # Finite concatenation including initial and terminal impulses -/
@[expose] public noncomputable section
namespace SingleControl.JumpEnergy
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Linearised.Wall
open scoped InnerProductSpace Topology ContDiff
variable {E : Type} [NormedAddCommGroup E] {x y z : E} {M R J : ℝ} {S : Set E}

/-- Endpoints are one-sided error values. The set records every attained
error, including both values at every jump. The three costs are respectively
integrated gradient, integrated residual norm and variation at jumps. -/
inductive Chain (E : Type) [NormedAddCommGroup E] :
    E → E → ℝ → ℝ → ℝ → Set E → Prop where
  | jump (x y : E) : Chain E x y 0 0 ‖y-x‖ {x,y}
  | interval (x y : E) (M R : ℝ) (S : Set E) (hm : 0 ≤ M) (hr : 0 ≤ R)
      (hx : x ∈ S) (hy : y ∈ S) (h : ∀ w ∈ S, ‖w‖ ≤ Real.exp M * (‖x‖+R)) :
      Chain E x y M R 0 S
  | append {x y z : E} {a b c d e f : ℝ} {S T : Set E} :
      Chain E x y a b c S → Chain E y z d e f T →
      Chain E x z (a+d) (b+e) (c+f) (S ∪ T)

theorem Chain.bounds (h : Chain E x y M R J S) :
    0 ≤ M ∧ 0 ≤ R ∧ 0 ≤ J ∧ x ∈ S ∧ y ∈ S ∧
    ∀ w ∈ S, ‖w‖ ≤ Real.exp M * (‖x‖ + R + J) := by
  induction h with
  | jump x y =>
    refine ⟨le_rfl,le_rfl,norm_nonneg _,by simp,by simp,?_⟩
    rintro w (rfl | hw)
    · simp
    have he : w = y := hw
    rw [he,Real.exp_zero,one_mul,add_zero,add_comm]
    simpa only [sub_add_cancel] using norm_add_le (y-x) x
  | interval x y M R S hm hr hx hy h =>
    exact ⟨hm,hr,le_rfl,hx,hy,by simpa only [add_zero]⟩
  | @append x y z a b c d e f S T _ _ h k =>
    obtain ⟨ha,hb,hc,hx,hy,h⟩ := h
    obtain ⟨hd,he,hf,_,hz,k⟩ := k
    refine ⟨add_nonneg ha hd,add_nonneg hb he,add_nonneg hc hf,Or.inl hx,Or.inr hz,?_⟩
    rintro w (hw | hw)
    · exact (h w hw).trans (mul_le_mul (Real.exp_le_exp.mpr (le_add_of_nonneg_right hd))
        (by linarith) (by positivity) (Real.exp_pos _).le)
    rw [add_comm a,Real.exp_add,mul_assoc]
    apply (k w hw).trans
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hl := mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr ha) (add_nonneg he hf)
    linarith only [h y hy,hl]

theorem across_jumps (h : Chain E x y M R J S) :
    sSup ((fun w => ‖w‖) '' S) ≤ Real.exp M * (‖x‖ + R + J) := by
  obtain ⟨_,_,_,hx,_,h⟩ := h.bounds
  exact csSup_le ⟨_,x,hx,rfl⟩ (by rintro _ ⟨w,hw,rfl⟩; exact h w hw)

variable {T : ℝ} {m r : ℝ → ℝ}

theorem segment {u : ℝ → E} (hT : 0 ≤ T)
    (hm : IntegrableOn m (Icc 0 T)) (hm' : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ m s)
    (hr : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ r s)
    (h : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ Real.exp (∫ s in (0:ℝ)..t, m s) *
      (‖u 0‖ + ∫ s in (0:ℝ)..T, r s)) :
    Chain E (u 0) (u T) (∫ s in (0:ℝ)..T, m s) (∫ s in (0:ℝ)..T, r s)
      0 (u '' Icc 0 T) := by
  have nonneg {f : ℝ → ℝ} (hf : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ f s) :
      0 ≤ ∫ s in (0:ℝ)..T, f s := by
    rw [intervalIntegral.integral_of_le hT,← integral_Icc_eq_integral_Ioc]
    exact integral_nonneg_of_ae hf
  refine Chain.interval _ _ _ _ _ (nonneg hm') (nonneg hr)
    ⟨0,left_mem_Icc.mpr hT,rfl⟩ ⟨T,right_mem_Icc.mpr hT,rfl⟩ ?_
  rintro _ ⟨t,ht,rfl⟩
  have hw := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (hm'.filter_mono (ae_mono (Measure.restrict_mono_set _ Ioc_subset_Icc_self)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hm)
  exact (h t ht).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hw)
    (add_nonneg (norm_nonneg _) (nonneg hr)))

variable {Ω Γ : Set Plane} {K ν : ℝ} {x y : H Ω} {F G : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
local notation "μ" => volume.restrict Ω

theorem bounded_interval (a : EnergyVelocity Ω ν T x F) (b : EnergyVelocity Ω ν T y G)
    (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K) (hν : 0 ≤ ν)
    (hf : MemLp F 2 τ) (hg : MemLp G 2 τ)
    (A : ℝ → Plane → Vec →L[ℝ] Vec)
    (hv : ∀ᵐ s ∂τ, ∀ i : Fin 2, ∀ᵐ z ∂μ,
      (b.w s).val i.succ z = A s z (vectorEquiv (axis i)))
    (hm : IntegrableOn m (Icc 0 T)) (hm' : ∀ᵐ s ∂τ, 0 ≤ m s)
    (hA : ∀ᵐ s ∂τ, ∀ᵐ z ∂μ, ‖A s z‖ ≤ m s) (hT : 0 ≤ T) :
    Chain (H Ω) (x-y) (a.U T-b.U T) (∫ s in (0:ℝ)..T, m s)
      (∫ s in (0:ℝ)..T, ‖project Ω (F s-G s)‖) 0 ((a.U-b.U) '' Icc 0 T) := by
  have he : (a.U-b.U) 0 = x-y := by rw [Pi.sub_apply,a.initial,b.initial]
  rw [← he]
  apply segment (u := a.U-b.U) (r := fun s => ‖project Ω (F s-G s)‖) hT hm hm'
    (Eventually.of_forall fun _ => norm_nonneg _)
  intro s hs
  rw [he]
  exact bounded a b dom l hν hf hg A hv hm hm' hA hs

end SingleControl.JumpEnergy

