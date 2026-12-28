module
public import SingleControl.ClearanceBridgeSelectorPartial

/-! # Joint derivatives of a varying smooth extension -/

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


/-- Smooth in space, jointly continuous with first spatial derivatives. -/
structure First (U : A → Plane → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (U i)
  joint : Continuous (fun q : A × Plane => U q.1 q.2)
  partials : ∀ v : Plane, Continuous (fun q : A × Plane => partialAt v (U q.1) q.2)

/-- Two orders of joint spatial derivatives suffice for the harmonic estimate. -/
structure Second (U : A → Plane → ℝ)  : Prop extends First U where
  next : ∀ v : Plane, First (fun i => partialAt v (U i))

variable {M N : A → Plane → ℝ} {a : A → ℝ → ℝ} {w : Plane → ℝ}

theorem First.fixed (hw : ContDiff ℝ ∞ w) : First (fun _ : A => w) :=
  ⟨fun _ => hw,hw.continuous.comp continuous_snd,fun v =>
    (partial_smooth v hw).continuous.comp continuous_snd⟩

theorem Second.fixed (hw : ContDiff ℝ ∞ w) : Second (fun _ : A => w) :=
  ⟨First.fixed hw, fun v => First.fixed (partial_smooth v hw)⟩

theorem First.add (hM : First M) (hN : First N) : First (fun i => M i + N i) := by
  refine ⟨fun i => (hM.smooth i).add (hN.smooth i),hM.joint.add hN.joint,fun v => ?_⟩
  simp only [partial_add v (hM.smooth _) (hN.smooth _)]
  exact (hM.partials v).add (hN.partials v)

theorem First.mul (hM : First M) (hN : First N) : First (fun i => M i * N i) := by
  refine ⟨fun i => (hM.smooth i).mul (hN.smooth i),hM.joint.mul hN.joint,fun v => ?_⟩
  simp only [partial_mul v (hM.smooth _) (hN.smooth _)]
  exact (hM.joint.mul (hN.partials v)).add (hN.joint.mul (hM.partials v))

theorem Second.mul (hM : Second M) (hN : Second N) : Second (fun i => M i * N i) := by
  refine ⟨hM.toFirst.mul hN.toFirst,fun v => ?_⟩
  simp only [partial_mul v (hM.smooth _) (hN.smooth _)]
  exact (hM.toFirst.mul (hN.next v)).add (hN.toFirst.mul (hM.next v))

theorem First.compose (hw : ContDiff ℝ ∞ w) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (h : Continuous (fun q : A × ℝ => a q.1 q.2))
    (hd : Continuous (fun q : A × ℝ => deriv (a q.1) q.2)) :
    First (fun i => a i ∘ w) := by
  have hv : Continuous (fun q : A × Plane => (q.1,w q.2)) :=
    continuous_fst.prodMk (hw.continuous.comp continuous_snd)
  refine ⟨fun i => (ha i).comp hw,h.comp hv,fun v => ?_⟩
  simp only [partial_comp v (ha _) hw]
  exact (hd.comp hv).mul ((partial_smooth v hw).continuous.comp continuous_snd)

theorem Second.compose (hw : ContDiff ℝ ∞ w) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hj : ∀ n, Continuous (fun q : A × ℝ => iteratedDeriv n (a q.1) q.2)) :
    Second (fun i => a i ∘ w) := by
  have h := hj 0
  have hd := hj 1
  have hd' := hj 2
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at h hd hd'
  refine ⟨First.compose hw ha h hd,fun v => ?_⟩
  simp only [partial_comp v (ha _) hw]
  exact (First.compose (a := fun i => deriv (a i)) hw
    (fun i => Injection.smooth_deriv (ha i)) hd hd').mul (First.fixed (partial_smooth v hw))

theorem Second.gradient_continuous (hM : Second M) :
    Continuous (fun q : A × Plane => gradient (M q.1) q.2) :=
  ((hM.partials (1,0)).smul continuous_const).add ((hM.partials (0,1)).smul continuous_const)

theorem Second.lap_continuous (hM : Second M) :
    Continuous (fun q : A × Plane => planarLap (M q.1) q.2) := by
  simp only [partial_lap (hM.smooth _)]
  exact ((hM.next (1,0)).partials (1,0)).add ((hM.next (0,1)).partials (0,1))

end SingleControl.ClearanceBridge.Vary
