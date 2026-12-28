module
public import SingleControl.ConePhysicalData

/-! # Equivalence with smooth physical inputs on strong intervals -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 590000
open Planar.ArcControl Planar.WallData
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {h : Domain Ω Γ}
  {ν K T M : ℝ} {r₀ : Scalar Ω} {r : ℝ → Scalar Ω} {R F : ℝ → H Ω}
  {Z u : ℝ → H1 Ω} {N φ : ℝ → Plane → ℝ}
  {g : Signals c T} {f : Lp (H Ω) 2 (time T)} {l : VelocityInterpolation Ω K}
  {Q : Type*} [TopologicalSpace Q] {d : Data Q} {p : Q}

theorem smooth_family (c : Arcs Ω Γ) (d : Data Q) (T : ℝ) :
    ∃ g : Q → Signals c T, Continuous g ∧ ∀ p,
      ∀ᵐ t ∂time T, ⇑(g p t) =ᵐ[Inlet.ds c] d.g p t ∘ c.ξ :=
  arc_signals c T d.value

/-- On the interval of strong vorticity, the actual velocity is the sum
of the unique variational solution and the harmonic lift. Time-dependent
normal data are permitted. The trace is supported on the two arcs. -/
theorem smooth_inputs (hd : d.Realizes h p T N φ)
    (ho : ∀ᵐ t ∂time T, OnWall c (φ t))
    (hg : ∀ᵐ t ∂time T, ⇑(g t) =ᵐ[Inlet.ds c] d.g p t ∘ c.ξ)
    (hν : 0 < ν) (hT : 0 < T) (hf : ⇑f =ᵐ[time T] F)
    (r₀ : Scalar Ω) (l : VelocityInterpolation Ω K) :
    let Z := normalPart (d.fields h p).U
    let x := val Ω (reconstruction h.curl_bijective r₀)
    (∃ r R u, Planar.WallData.Solution h ν T F N φ r₀ r R u) ∧
    (∃ w U, Solution l ν x Z f (wallSignal h c T g) w U) ∧
    ∀ r R u w U, Planar.WallData.Solution h ν T F N φ r₀ r R u →
      Solution l ν x Z f (wallSignal h c T g) w U →
      (∀ t ∈ Icc 0 T, (u t).val 0 = U t + Z t) ∧
        ⇑w =ᵐ[time T] fun t => reconstruction h.curl_bijective (r t) := by
  refine (data_field d h p T).elim ?_
  intro M hb
  refine ⟨hd.exists_solution hν hT ((Lp.memLp f).ae_eq hf) r₀,
    solve h hν hT l (val_mem Ω _) hb.2 hb.1 f (wallSignal_trace h g),?_⟩
  intro r R u w U a b
  refine physical_agreement a (fun _ ht => hd.flow ht) ho ?_ hf hb.2 hb.1 hν b
  filter_upwards [hg,ae_restrict_mem measurableSet_Icc] with t he ht
  filter_upwards [he,ae_restrict_mem (μ := (volume : Measure ℝ))
    (show MeasurableSet (Planar.ArcControl.region c) from
      measurableSet_Ioo.union measurableSet_Ioo)] with y hy hy'
  exact hy.trans (hd.scalar t ht (c.frontier_mem h
    (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self hy')))
end SingleControl.Cone.Rough
