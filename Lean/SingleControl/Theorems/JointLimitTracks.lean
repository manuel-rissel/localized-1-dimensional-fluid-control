module
public import SingleControl.Theorems.JointLimitRuns

/-! # Compactness for moving data and every control coefficient -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace


open Planar.ArcControl

variable {A Γ E : Set Plane} {L K δ T : ℝ} {f : Frame L} {c : Arcs (interior A) Γ}
variable {ι : Type} [Fintype ι]
variable {K₀ P : Type} [TopologicalSpace K₀] [TopologicalSpace P]
  {α₀ : P → ℝ → ℝ} {β₀ : ι → P → ℝ → ℝ}

structure AlongList (X₀ : C(K₀,Solenoidal (interior A))) (J : C(K₀,Reset.Drive (interior A) T))
    (α₀ : P → ℝ → ℝ) (β₀ : ι → P → ℝ → ℝ) (a b : ℝ)
    (v : ℕ → K₀ × P) (w : K₀ × P) : Prop where
  start : Tendsto (fun n => (X₀ (v n).1).val) atTop (𝓝 (X₀ w.1).val)
  drive : Tendsto (fun n => J (v n).1) atTop (𝓝 (J w.1))
  drift : TendstoUniformlyOn (fun n => α₀ (v n).2) (α₀ w.2) atTop (Icc 0 T)
  scalar : ∀ i, TendstoUniformlyOn (fun n => β₀ i (v n).2) (β₀ i w.2) atTop (Icc a b)

theorem list_tracks {I : Set ℝ} (ha : Cone.Background T T I α₀)
    (hd : ∀ i, Continuous (fun z : P × ℝ => β₀ i z.1 z.2))
    (X₀ : C(K₀,Solenoidal (interior A))) (J : C(K₀,Reset.Drive (interior A) T)) (a b : ℝ) :
    Tracks (AlongList X₀ J α₀ β₀ a b) := by
  let g (s : K₀ × P) (i : ι) : C(Icc a b,ℝ) :=
    ⟨fun t => β₀ i s.2 t,(hd i).comp (continuous_const.prodMk continuous_subtype_val)⟩
  have hc : Continuous g := by
    apply continuous_pi
    intro i
    exact ContinuousMap.continuous_of_continuous_uncurry _
      ((hd i).comp (continuous_fst.snd.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hx : Continuous (fun i : K₀ × P => (X₀ i.1).val) :=
    continuous_subtype_val.comp (X₀.continuous.comp continuous_fst)
  have hf : Continuous (fun i : K₀ × P => J i.1) := J.continuous.comp continuous_fst
  have ht := ((Tracks.image hx).and (Tracks.image hf)).and
    ((tracks_controls (K := K₀) ha 0 T).and (Tracks.image hc))
  refine ht.mono fun v w h => ⟨h.1.1,h.1.2,h.2.1,?_⟩
  intro i
  have hi := tendsto_pi_nhds.mp h.2.2 i
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hi ε hε] with n hn
  intro t hmem
  rw [dist_comm]
  exact (ContinuousMap.dist_apply_le_dist (f := g (v n) i) (g := g w i) ⟨t,hmem⟩).trans_lt hn

/-- One effective family and one realized mesh family at fixed angle. -/
structure SlotRound (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (l : VelocityInterpolation (interior A) K) (a b s μ : ℝ)
    (X₀ : C(K₀,Solenoidal (interior A))) (J : C(K₀,Reset.Drive (interior A) T))
    (y : Cone.Rough.BoundaryData c) (z : ι → Cone.Rough.BoundaryData c)
    (Y : H (interior A)) (φ : ℝ → ℝ)
    (α₀ : P → ℝ → ℝ) (β₀ : ι → P → ℝ → ℝ)
    (U : P → Lp ℝ 2 (time T)) (R : P → ι → Lp ℝ 2 (time T))
    (B₁ : P → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T)
    (M N : Scalar (interior A) →L[ℝ] H (interior A)) (η ε bound : ℝ) where
  e : ι → Wall L
  size : ∀ i, ‖e i‖ ≤ bound
  D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T
  transport : Transported D (window a b μ M N)
  solution : ∀ x : K₀ × P,
    SlotAnswer tube dom l s (X₀ x.1) (J x.1) y z (U x.2) (R x.2) (B₁ x.2) D e
  kicked : ℕ → K₀ × P → Scalar (interior A)
  trial : ∀ n, Trial dom c Y φ X₀ J α₀ (kicked n) η (ε/3)
  limit : ∀ p : ℕ → ℕ, Tendsto p atTop atTop → ∀ v w, AlongList X₀ J α₀ β₀ a b v w →
    Tendsto (fun n => kicked (p n) (v n)) atTop (𝓝 (solution w).endValue)

end SingleControl.Calibration
