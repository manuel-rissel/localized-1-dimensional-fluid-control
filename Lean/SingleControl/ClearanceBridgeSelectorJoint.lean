module
public import SingleControl.ClearanceBridgeSelectorHarmonic

/-! # Joint continuity of the harmonic velocities on the closed domain -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open SingleControl.SignedRealization (Law)
open SingleControl.Cone.Rough Planar.ArcControl Metric

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {I : Law p}
  {dom : Domain Ω Γ} {Y : H Ω} {A : Type} [TopologicalSpace A]
  {D : Set (A × Plane)} {W U : A → Plane → Plane} {l v : A → Cut.Passage Ω}
  {S : A → ℝ} {ε δ t T : ℝ}

variable {g k : Leg dom p Y I} {F : A → Leg dom p Y I} {i j : A} {x y : Plane}


variable {M : A → Plane → ℝ} {s : A → Switched.Stream}

theorem harmonic_joint (dom : Domain Ω Γ) (hs : ∀ i, (s i).Harmonic Ω)
    (hM : Second M) (he : ∀ i, EqOn (s i).ψ (M i) (frontier Ω)) :
    Continuous (fun q : A × (closure Ω) => gradient (s q.1).ψ q.2) := by
  obtain ⟨C,hC,h⟩ := harmonic_difference dom
  rw [continuous_iff_continuousAt]
  intro q
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/2/C
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : C*δ = ε/2 := by unfold δ; rw [mul_div_cancel₀ _ hC.ne']
  have hl := nearby_extension dom (b := fun i => planarLap (M i)) hM.lap_continuous q.1 hδ
  have hg := nearby_extension dom (b := fun i => gradient (M i)) hM.gradient_continuous q.1 hδ
  have hc : Continuous (fun z : A × (closure Ω) => gradient (s q.1).ψ z.2) :=
    (continuous_gradient (s q.1).smooth).comp (continuous_subtype_val.comp continuous_snd)
  have ht : Tendsto (@Prod.fst A (closure Ω)) (𝓝 q) (𝓝 q.1) := continuous_fst.continuousAt
  filter_upwards [ht.eventually hl,ht.eventually hg,
    Metric.tendsto_nhds.mp (hc.tendsto q) _ (half_pos hε)] with z hz hw hz'
  have hz'' := h _ _ _ _ (hs z.1) (hs q.1) (hM.smooth _) (hM.smooth _) (he _) (he _) δ hδ.le
    (fun x hx => by simpa only [Real.norm_eq_abs] using hz x hx) hw _ z.2.property
  rw [hd,← dist_eq_norm] at hz''
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hz'' hz').trans_eq
    (add_halves _))

theorem Family.of_extension (hd : Continuous (fun i => (F i).duration))
    (hM : Second M) (he : ∀ i, EqOn (F i).s.ψ (M i) (frontier Ω)) :
    Family F := by
  have h := harmonic_joint dom (s := fun i => (F i).s)
    (fun i => (F i).trace.1) hM he
  have h' (j : Fin 2) := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j).comp h
  have hv : Continuous (fun z : A × (closure Ω) => Extension.field (F z.1).s.ψ z.2) := by
    have k := (h' 1).neg.prodMk (h' 0)
    simpa only [Function.comp_def,Pi.neg_apply,gradient_zero,gradient_one,Extension.field] using k
  have heq (z : A × (closure Ω)) :
      velocity (F z.1) z.2 = (F z.1).duration • Extension.field (F z.1).s.ψ z.2 := by
    rw [velocity,(F z.1).agrees z.2.property,Pi.neg_apply,neg_neg]
  unfold Family
  simp only [heq]
  exact (hd.comp continuous_fst).smul hv

end SingleControl.ClearanceBridge.Vary
