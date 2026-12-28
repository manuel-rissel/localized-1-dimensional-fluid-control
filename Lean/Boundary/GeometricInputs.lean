module

public import Boundary.ReferenceDrift
public import Boundary.ReferenceLabels
public import Boundary.ReferenceReversal
public import Boundary.EscapeGeometry
public import Boundary.ThinVelocity
public import Boundary.PulseRead
public import Boundary.GeometricComparison
public import Boundary.ExactRead

/-!
# From reference trajectories to comparison windows

Both comparisons use the same error in the drift of the controlled
solution. The escape condition gives the windows for reversal. For
incoming data, compactness of the parameter ball makes the reading
stable along every sequence of controls, with no continuity assumption
on the choice of parameter as a function of the compression scale.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial Metric Filter
open scoped Topology

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem continuous_incoming {a : E →ᵃ[ℝ] (Plane → ℝ)}
    (hc : Continuous (fun p : E × Plane => a p.1 p.2))
    (l : VorticityLift c) (S : ℝ) (n : ℕ) (r : ℝ) :
    Continuous (fun s : (ℝ × Plane) × closedBall (0 : E) r =>
      incoming (a s.2) S n s.1.1 * l.ζ s.1.2) := by
  apply Continuous.mul _ (l.smooth.continuous.comp continuous_fst.snd)
  unfold incoming stitch
  apply continuous_finsetSum
  intro j _
  have ht : Continuous (cycleClock S S 1 n j) := by unfold cycleClock; fun_prop
  exact hc.comp ((continuous_subtype_val.comp continuous_snd).prodMk
    (continuous_const.prodMk ((displacement_smooth Profiles.ρ_smooth).continuous.comp
      (ht.comp continuous_fst.fst))))

theorem geometric_inputs {w : HarmonicLifts c} (l : TraceLifts w) {ν b S : ℝ}
    (hν : 0 < ν) (hd : Characteristics.Coordinates w.flow S)
    {a : E →ᵃ[ℝ] (Plane → ℝ)} (hc : Continuous (fun p : E × Plane => a p.1 p.2))
    (ha : ∀ p, Continuous (a p) ∧ tsupport (a p) ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4))
    {n : ℕ} (hn : 0 < n)
    (he : Escape Ω (pulseFlow w S n hd.positive hn) S (fun t y => outgoing S n t * l.scalar.ζ y))
    {α : ℝ → ℝ → ℝ} {β : ℝ → E → ℝ → ℝ} (hs : Scheduled a S b n α β)
    {r : ℝ} (p : ℝ → closedBall (0 : E) r)
    {u : ℝ → H Ω} {z v : ℝ → ℝ → Scalar Ω} {D : ℝ → Drift Ω}
    {i o : ℝ → ℝ → Scalar Ω} {F : ℝ → H Ω} {w₀ : ℝ → X Ω}
    (hpart : ∀ᶠ δ in 𝓝[>] (0:ℝ), Parts l ν b S δ F (w₀ δ) (α δ) (β δ (p δ))
      (a (p δ)) n (u δ) (z δ) (v δ) (D δ) (i δ) (o δ))
    {m : ℝ → ℝ → ℝ}
    (hbound : ∀ᶠ δ in 𝓝[>] (0:ℝ), CurlBound w.mean.dom S (z δ) (m δ)) :
    let e := driftSize w.mean.dom m o
    ReversalWindows ν S D (fun t y => outgoing S n t * l.scalar.ζ y) e ∧
      ∀ q : TestSpace Ω, TransportWindows ν S D
        (fun δ t y => incoming (a (p δ)) S n t * l.scalar.ζ y) e q
        (fun δ => ((w.switched (w.pullbacks S)).fields.geometry hd).terminal hd q.val ha n
          (p δ)) := by
  intro e
  have dom := w.mean.dom
  obtain ⟨B,hB,hb⟩ := incoming_bound hc (fun y => (ha y).2) n r
  obtain ⟨M,hM,hm⟩ := signal_bounds c hc (fun y => (ha y).2) l.scalar n r
  obtain ⟨C,hC,hnear⟩ := near_drift l dom.thin_velocity hν hd.positive n hB hM
  have hD : ∀ᶠ δ in 𝓝[>] (0:ℝ), NearDrift (D δ) (referenceVelocity w S n) (e δ) C S := by
    filter_upwards [hpart,hbound,self_mem_nhdsWithin] with δ hp hk hδ
    exact hnear hδ ((hs δ hδ).1 (p δ)) (ha (p δ)).2 (hb _ (p δ).property)
      (hm _ (p δ).property).1 hp hk
  have hg := Escape.geometry dom (referenceVelocity_smooth w S n) hd.positive he
  refine ⟨ReversalGeometry.windows dom.isOpen hg hν hd.positive hC hD, ?_⟩
  intro q
  refine label_windows dom.isOpen ?_ hν hC hD
  intro σ
  let : CompactSpace (closedBall (0 : E) r) := isCompact_iff_compactSpace.mp
    (isCompact_closedBall (0 : E) r)
  exact exact_labels dom
    (f := fun x : closedBall (0 : E) r => fun t y => incoming (a x) S n t * l.scalar.ζ y)
    (continuous_incoming hc l.scalar S n r) (fun j => p (σ j))
    (pulse_read l hd hn ha q (fun j => p (σ j)))

end LocalizedBoundary
