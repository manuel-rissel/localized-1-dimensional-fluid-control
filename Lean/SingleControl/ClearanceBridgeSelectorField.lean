module
public import SingleControl.ClearanceBridgeSelectorCoordinate

/-! # From scalar selectors to harmonic fields -/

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


variable {f : A → ℝ → ℝ}

/-- Joint derivatives of arbitrary zero-extended arclength traces. -/
theorem Family.trace (hd : Continuous (fun i => (F i).duration))
    (hj : ∀ n, Continuous (fun q : A × ℝ => iteratedDeriv n (F q.1).q q.2)) :
    Family F := by
  obtain ⟨u,_,hu,hz⟩ := Separate.extend_inlet dom (Inlet.inlet_trace p)
  obtain ⟨w,hw,he⟩ := inlet_coordinate dom c
  have h := Second.compose (a := fun i => (F i).q) hw
    (fun i => (F i).permitted.trace.smooth) hj
  refine Family.of_extension hd ((Second.fixed (u.smooth.pow 2)).mul h) ?_
  intro i x hx
  simp only [Pi.mul_apply,Function.comp_apply]
  by_cases hmem : x ∈ c.ξ '' Ioo 0 c.L
  · obtain ⟨y,hy,rfl⟩ := hmem
    rw [he y hy,hu y hy,(F i).trace.2.1 y hy]
  rw [(F i).trace.2.2 _ hx hmem,hz _ hx hmem,zero_pow (by decide : 2 ≠ 0),zero_mul]

/-- Joint derivatives of the scalar functions of height suffice,
without continuity of any chosen extension to the exterior. -/
theorem Family.level (hd : Continuous (fun i => (F i).duration))
    (he : ∀ i y, (F i).q y = I.φ y * f i (p.u y))
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hj : ∀ n, Continuous (fun q : A × ℝ => iteratedDeriv n (f q.1) q.2)) :
    Family F := by
  obtain ⟨u,_,hu,_⟩ := Separate.extend_inlet dom (Inlet.inlet_trace p)
  obtain ⟨B,hB⟩ := Signed.weighted_stream dom p I.trace
  refine Family.of_extension hd ((Second.fixed B.smooth).mul (Second.compose u.smooth hf hj)) ?_
  intro i x hx
  simp only [Pi.mul_apply,Function.comp_apply]
  by_cases hmem : x ∈ c.ξ '' Ioo 0 c.L
  · obtain ⟨y,hy,rfl⟩ := hmem
    rw [hu y hy,(F i).trace.2.1 y hy,he i y,hB.2.1 y hy,mul_assoc]
  rw [(F i).trace.2.2 _ hx hmem,hB.2.2 _ hx hmem,zero_mul]

/-- A signed scalar multiple of a fixed available trace may pass through zero. -/
theorem Family.scaled {q : ℝ → ℝ} {r : A → ℝ} (hd : Continuous (fun i => (F i).duration))
    (he : ∀ i, (F i).q = r i • q) (hq : ContDiff ℝ ∞ q) (hr : Continuous r) :
    Family F := by
  apply Family.trace hd
  intro n
  have h (i : A) : iteratedDeriv n (F i).q = r i • iteratedDeriv n q := by
    rw [he i]
    funext x
    exact iteratedDeriv_const_smul (hq.contDiffAt.of_le (by simp)) (r i)
  simp only [h,Pi.smul_apply]
  exact (hr.comp continuous_fst).smul
    ((hq.continuous_iteratedDeriv n (by simp)).comp continuous_snd)

end SingleControl.ClearanceBridge.Vary
