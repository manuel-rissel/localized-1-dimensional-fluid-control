module
public import SingleControl.Theorems.SimulationMesh

/-! # Piecewise smooth forcing, allowing changes at every older jump -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Simulation
open Set MeasureTheory Auxiliary UniformReturn Increments

variable {a b c s t δ T k A B : ℝ} {m r : ℝ → ℝ}
  {X R J : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace J]
  {P : Clock X R T} {N : Finset ℝ} {D : ℝ → X} {Z : ℝ → C(J,X)}
  {g : Response J X R}

def Pieces (N : Finset ℝ) (a b : ℝ) (H : ℝ → ℝ → Prop) : Prop :=
  ∀ s t, a ≤ s → s < t → t ≤ b → (∀ z ∈ N, z ∉ Ioo s t) → H s t

theorem integral_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hst : s ≤ t) (h : EqOn f g (Ioo s t)) :
    (∫ u in s..t, f u) = ∫ u in s..t, g u := by
  rw [intervalIntegral.integral_of_le hst,intervalIntegral.integral_of_le hst,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo (fun _ h' => h h')

theorem integrable_pieces (hab : a < b)
    (h : Pieces N a b fun s t => ∃ f, EqOn m f (Ioo s t) ∧ IntegrableOn f (Icc s t)) :
    IntegrableOn m (Icc a b) := by
  refine (mesh_induction (fun s t => s ≤ t ∧ IntegrableOn m (Icc s t)) N hab zero_lt_one
    ?_ ?_).2
  · rintro s r t ⟨hs,hm⟩ ⟨ht,hn⟩
    refine ⟨hs.trans ht,?_⟩
    rw [← Icc_union_Icc_eq_Icc hs ht]
    exact hm.union hn
  · intro s t hs hst ht _ hn
    obtain ⟨f,hf,hi⟩ := h s t hs hst ht hn
    refine ⟨hst.le,?_⟩
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact (hi.mono_set Ioo_subset_Icc_self).congr_fun (fun _ h' => (hf h').symm) measurableSet_Ioo

theorem cost_eq {m' : ℝ → ℝ} (hst : s ≤ t) (h : EqOn m m' (Ioo s t)) (A : ℝ) :
    cost m A s t = cost m' A s t := by
  rw [cost,cost,integral_eq hst h]

/-- Each piece has its own smooth extension. Neither the endpoint value of D
nor the choice between one-sided limits at a discontinuity affects a jump. -/
theorem schedule [CompleteSpace X] (h : Mesh P N δ D Z a b g)
    (hd : Pieces N a b fun s t => ∃ d, Continuous d ∧ EqOn D d (Ioo s t) ∧
      ∀ r ∈ Icc s t, d r ∈ space P)
    (hz : ∀ z ∈ N, ∀ j, Z z j ∈ space P) :
    Schedule P a b g := by
  induction h with
  | @cell a b hw hδ hn =>
    obtain ⟨d,hc,he,h⟩ := hd a b le_rfl hw.2.1 le_rfl hn
    rw [integral_eq hw.2.1.le he]
    exact (Mesh.cell hw hδ hn).schedule hc h hz
  | append h k ih ik =>
    exact join_schedule (ih fun s t hs hst ht => hd s t hs hst (ht.trans k.window.2.1.le))
      (ik fun s t hs hst => hd s t (h.window.2.1.le.trans hs) hst)

theorem finish {A B e d ε : ℝ} {m r : ℝ → ℝ}
    (h : Estimate (cost m A a b) (cost r B a b) e d) (he : 0 ≤ e)
    (hA : A*(b-a) < ε) (hB : B*(b-a) < ε) :
    d ≤ Real.exp ((∫ t in a..b, m t) + ε) * (e + ((∫ t in a..b, r t) + ε)) :=
  (h.weaken he (add_le_add le_rfl hA.le) (add_le_add le_rfl hB.le)).2.2

end SingleControl.Theorems.Simulation
