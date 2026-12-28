module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedExistence
public import ControlFoundations.ForceShift
public import ControlFoundations.FinalInterval

/-!
# Confining the auxiliary coefficient family to a prescribed final interval

Run the solution with the prescribed force alone until time T − δ. Its exact
mean law makes the target compatible with the translated force on [0,δ].
The same family suffices on this shorter interval. Translation preserves
the diagonal case where both slots contain the same field. The resulting
coefficients have compact support strictly between T − δ and T.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.FinalControlWindow

open Set MeasureTheory Registry FinalInterval WeakGluing

variable {ω : Set Torus} {G : Fin 2 → C(Torus,Plane)}
    {ν T a δ : ℝ} {r : ℕ} {f u : ℝ → L2} {x target : L2} {c : Coeff}

theorem shift_support (hc : Admissible δ c) (a : ℝ) (i : Fin 2) :
    tsupport (shift a c i) ⊆ Ioo a (a+δ) := by
  have hs : tsupport (shift a c i) ⊆ (fun t => t-a) ⁻¹' tsupport (c i) := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_id.sub continuous_const))
    intro t ht
    exact subset_tsupport (c i) ht
  intro t ht
  have h : t-a ∈ Ioo 0 δ := (hc i).2.2 (hs ht)
  exact ⟨sub_pos.mp h.1,by linarith [h.2]⟩

theorem join_total_force (hc : Admissible δ c) (a : ℝ) (f : ℝ → L2)
    (G : Fin 2 → C(Torus,Plane)) :
    join a f (totalForce (fun t => f (a+t)) G c) = totalForce f G (shift a c) := by
  funext t
  rcases le_or_gt t a with ht | ht
  · have hz : ∀ i, shift a c i t = 0 := by
      intro i
      by_contra hn
      exact ht.not_gt ((shift_support hc a i) (subset_tsupport _ hn)).1
    simp only [join_left _ _ ht,totalForce,forcing,hz,zero_smul,Finset.sum_const_zero,add_zero]
  · simp only [join_right _ _ ht,totalForce,forcing,shift,show a + (t-a) = t by linarith]

/-- The mean compatibility condition at the start of the last interval. -/
theorem remaining_mean (ha : 0 < a) (hd : 0 < δ) (hs : a+δ = T)
    (hg : Profiles ω G) (hf : PrescribedForce r T f) (hu : Solution ν a x f u)
    (hm : mean target = mean x + (∫ t in (0:ℝ)..T, mean (f t))) :
    mean target = mean (u a) + (∫ t in (0:ℝ)..δ, mean (f (a+t))) := by
  have hat : a ≤ T := by linarith
  have hfirst : PrescribedForce r a f := by
    simpa only [zero_add] using
      (ForceCost.shift_prescribed hf (a := 0) le_rfl ha.le (by simpa using hat))
  have hu' : Solution ν a x (totalForce f G 0) u := by
    have he : totalForce f G 0 = f := by funext t; simp [totalForce,forcing]
    rwa [he]
  have hi := ForcedMean.integrable_mean hf.1
  have h₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ha.le).mpr
    (hi.mono_set (Icc_subset_Icc_right hat))
  have h₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hat).mpr
    (hi.mono_set (Icc_subset_Icc_left ha.le))
  rw [hm,ForcedMean.balance hg hfirst hu' (right_mem_Icc.mpr ha.le),
    intervalIntegral.integral_comp_add_left (fun t => mean (f t)) a,add_zero,hs,add_assoc,
    intervalIntegral.integral_add_adjacent_intervals h₁ h₂]

/-- Both coefficients can be confined to any prescribed final window, with
the same endpoint accuracy, exact projection, and fixed spatial profiles. -/
theorem final_interval (hg : Profiles ω G)
    (hctrl : ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ r : ℕ,
      ∀ f : ℝ → L2, PrescribedForce r T f →
      ∀ x target : L2, Velocity x → Velocity target → MemHs r target →
      mean target = mean x + (∫ t in (0:ℝ)..T, mean (f t)) →
      ∀ ε : ℝ, 0 < ε → ∀ E : Submodule ℝ L2, FiniteDimensional ℝ E →
      ∃ c : Coeff, Admissible T c ∧ ∃ u : ℝ → L2,
        Solution ν T x (totalForce f G c) u ∧ Terminal r ε E (u T) target) :
    ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ r : ℕ,
    ∀ f : ℝ → L2, PrescribedForce r T f →
    ∀ x target : L2, Velocity x → Velocity target → MemHs r target →
    mean target = mean x + (∫ t in (0:ℝ)..T, mean (f t)) →
    ∀ ε : ℝ, 0 < ε → ∀ E : Submodule ℝ L2, FiniteDimensional ℝ E →
    ∀ δ : ℝ, 0 < δ → δ < T →
    ∃ c : Coeff, Admissible T c ∧ (∀ i, tsupport (c i) ⊆ Ioo (T-δ) T) ∧
      (∀ t ≤ T-δ, totalForce f G c t = f t) ∧
      ∃ u : ℝ → L2, Solution ν T x (totalForce f G c) u ∧ Terminal r ε E (u T) target := by
  intro ν T hν _ r f hf x y hx hy hr hm ε hε E hE δ hd hlt
  let a := T-δ
  have ha : 0 < a := sub_pos.mpr hlt
  have hs : a+δ = T := sub_add_cancel _ _
  have hfirst : PrescribedForce r a f := by
    simpa only [zero_add] using (ForceCost.shift_prescribed hf (a := 0)
      le_rfl ha.le (by rw [zero_add]; linarith))
  obtain ⟨u,hu⟩ := ForcedExistence.solution hν ha hfirst hx
  have hf' := ForceCost.shift_prescribed hf ha.le hd.le hs.le
  have hm' := remaining_mean ha hd hs hg hf hu hm
  obtain ⟨c,hc,v,hv,hend⟩ := hctrl ν δ hν hd r _ hf' (u a) y
    (hu.solenoidal a (right_mem_Icc.mpr ha.le)) hy hr hm' ε hε E hE
  have hj := join_solution ha hd hu hv
  rw [join_total_force hc,hs] at hj
  have ht := join_terminal a δ hd u v
  rw [hs] at ht
  have hc' := shift_admissible ha.le hc
  have hsupp := shift_support hc a
  rw [hs] at hc' hsupp
  refine ⟨shift a c,hc',hsupp,?_,join a u v,hj,by rwa [ht]⟩
  intro t hta
  have hz : ∀ i, shift a c i t = 0 := by
    intro i
    by_contra hn
    exact hta.not_gt ((hsupp i) (subset_tsupport _ hn)).1
  simp [totalForce,forcing,hz]

end ControlFoundations.FinalControlWindow
