module
public import SingleControl.ConeHeatEstimate

/-! # Differentiation of the passive drift equation in time -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {T t : ℝ} {J : ℝ → H Ω}

variable {D D' : ℝ → Scalar Ω →L[ℝ] H Ω} {W W' : ℝ → H Ω}

section
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {D D' : ℝ → E →L[ℝ] X} {W W' J K : ℝ → X} {u v : ℝ → E}

private theorem product_prim (hd : ContinuousOn D (Icc 0 T))
    (hd' : ContinuousOn D' (Icc 0 T)) (hw : ContinuousOn W (Icc 0 T))
    (hw' : ContinuousOn W' (Icc 0 T)) (hw₀ : W 0 = 0)
    (he : ∀ t ∈ Ioo 0 T, HasDerivAt D (D' t) t)
    (hf : ∀ t ∈ Ioo 0 T, HasDerivAt W (W' t) t)
    (hv : ContinuousOn v (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    prim (fun r => D r (v r) + (D' r (prim v r) + W' r)) t = D t (prim v t) + W t := by
  have hp := prim_cont (ht.1.trans ht.2) hv.integrableOn_Icc
  have h : (∫ r in (0:ℝ)..t, D r (v r) + (D' r (prim v r) + W' r)) =
      D t (prim v t) + W t - (D 0 (prim v 0) + W 0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (f := fun r => D r (prim v r) + W r)
    · rw [uIcc_of_le ht.1]
      exact ((hd.clm_apply hp).add hw).mono (Icc_subset_Icc_right ht.2)
    · rw [min_eq_left ht.1,max_eq_right ht.1]
      intro s hs
      have hi : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans_le ht.2⟩
      refine (((he s hi).clm_apply (prim_deriv hv hi)).add (hf s hi)).hasDerivWithinAt.congr_deriv ?_
      abel
    · exact prefix_cont ((hd.clm_apply hv).add ((hd'.clm_apply hp).add hw')) ht
  simpa only [prim_zero,map_zero,hw₀,add_zero,sub_zero] using! h

private theorem product_error (hd : ContinuousOn D (Icc 0 T))
    (hd' : ContinuousOn D' (Icc 0 T)) (hw : ContinuousOn W (Icc 0 T))
    (hw' : ContinuousOn W' (Icc 0 T)) (hw₀ : W 0 = 0)
    (he : ∀ t ∈ Ioo 0 T, HasDerivAt D (D' t) t)
    (hf : ∀ t ∈ Ioo 0 T, HasDerivAt W (W' t) t)
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hj : ∀ t ∈ Icc 0 T, J t = D t (u t) + W t)
    (hk : ∀ t ∈ Icc 0 T, K t = D t (v t) + (D' t (u t) + W' t))
    (ht : t ∈ Icc 0 T) :
    J t - prim K t = D t (u t - prim v t) - prim (fun r => D' r (u r - prim v r)) t := by
  have hp := prim_cont (ht.1.trans ht.2) hv.integrableOn_Icc
  have hK : prim K t = D t (prim v t) + W t + prim (fun r => D' r (u r - prim v r)) t := by
    rw [← product_prim hd hd' hw hw' hw₀ he hf hv ht,prim,prim,prim,
      ← intervalIntegral.integral_add
        (f := fun r => D r (v r) + (D' r (prim v r) + W' r))
        (g := fun r => D' r (u r - prim v r))
        (prefix_cont ((hd.clm_apply hv).add ((hd'.clm_apply hp).add hw')) ht)
        (prefix_cont (hd'.clm_apply (hu.sub hp)) ht)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro s hs
    dsimp only
    rw [hk _ (Icc_subset_Icc_right ht.2 hs),map_sub]
    abel
  rw [hj t ht,hK,map_sub]
  abel

end

/-- Differentiate in time by solving a second heat problem and
integrating its solution. A Grönwall comparison removes the apparent
dependence of the differentiated forcing on the undifferentiated path. -/
theorem heat_derivative (h : Domain Ω Γ) (hT : 0 < T)
    (hd : ContinuousOn D (Icc 0 T)) (hd' : ContinuousOn D' (Icc 0 T))
    (hw : ContinuousOn W (Icc 0 T)) (hw' : ContinuousOn W' (Icc 0 T)) (hw₀ : W 0 = 0)
    (he : ∀ t ∈ Ioo 0 T, HasDerivAt D (D' t) t)
    (hf : ∀ t ∈ Ioo 0 T, HasDerivAt W (W' t) t)
    (p : HeatPath 1 T (0 : Scalar Ω) J)
    (hj : ∀ t ∈ Icc 0 T, J t = D t (p.z t) + W t) :
    ∃ (K : ℝ → H Ω) (v : HeatPath 1 T (0 : Scalar Ω) K),
      (∀ t ∈ Icc 0 T, K t = D t (v.z t) + (D' t (p.z t) + W' t)) ∧
      (∀ t ∈ Icc 0 T, p.z t = prim v.z t) ∧
      (∀ t ∈ Icc 0 T, DirichletGraph (p.z t) (prim v.G t)) := by
  obtain ⟨K,hK,v,hk⟩ := h.drift_heat one_pos hT (fun t => D' t (p.z t) + W' t)
    (c_mem ((hd'.clm_apply p.continuous).add hw')) D (c_mem hd) 0
  have hki : IntegrableOn K (Icc 0 T) := hK.integrable (by norm_num)
  obtain ⟨q,hq,hg,_,hgraph⟩ := heat_prim v hT hki
  have hc : ContinuousOn J (Icc 0 T) :=
    ((hd.clm_apply p.continuous).add hw).congr hj
  have hpc := prim_cont hT.le hki
  have hz : ∀ t ∈ Icc 0 T, p.z t = prim v.z t := by
    intro t ht
    apply sub_eq_zero.mp
    have hp := prim_cont hT.le v.continuous.integrableOn_Icc
    refine zero_of_flux (u := fun s => p.z s - prim v.z s) (F := fun s => J s - prim K s)
      hT.le (p.continuous.sub hp) (hc.sub hpc) hd hd'
      (fun _ hs => product_error hd hd' hw hw' hw₀ he hf p.continuous v.continuous hj hk hs)
      ?_ ht
    intro s hs
    have h₁ := p.difference q one_pos (c_mem hc) (c_mem hpc) s hs
    rw [hq,inv_one,one_mul] at h₁
    exact h₁
  refine ⟨K,v,hk,hz,?_⟩
  intro s hs
  rw [hz s hs,← hq,← hg]
  exact hgraph s hs

end SingleControl.Cone.Passive
