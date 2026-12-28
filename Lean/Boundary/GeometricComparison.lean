module
public import Boundary.Parts
public import Boundary.CollarEstimate
public import Boundary.ProgramBounds
public import Boundary.WindowLimit
public import Boundary.TerminalApprox
public import Boundary.Density

/-!
# From wall contact to terminal comparison

Fix the number of cycles and allow the parameter to vary with the scale.
The same velocity transports the prescribed force, the initial curl and
both boundary signals. First estimate the pulse that reverses the flow.
Then replace the free initial curl by one smooth function. Contraction
on both sides of the comparison makes this replacement uniform in the
parameter, without any bound on the initial curl in the supremum norm.
-/
@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial Filter MeasureTheory
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {w : HarmonicLifts c} {l : TraceLifts w}
  {ν b S : ℝ} {F : ℝ → H Ω} {y : ℝ → X Ω} {α β : ℝ → ℝ → ℝ}
  {a : ℝ → Plane → ℝ} {n : ℕ} {u : ℝ → H Ω} {z v : ℝ → ℝ → Scalar Ω}

theorem parts_family (hν : 0 < ν) (hS : 0 < S) (hb : 0 < b)
    (hf : MemLp F 2 (volume.restrict (Icc 0 b)))
    (hs : ∀ δ : ℝ, 0 < δ → IsSchedule Profiles.ρ (a δ) S b δ n (α δ) (β δ))
    (ha : ∀ δ, ContDiff ℝ ∞ (a δ))
    (hs' : ∀ δ, tsupport (a δ) ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4))
    (he : ∀ᶠ δ in 𝓝[>] (0:ℝ), Matched l ν b S δ F (y (b-δ*S)) (α δ) (β δ)
      (u δ) (z δ) (v δ)) :
    ∃ (D : ℝ → Drift Ω) (i o : ℝ → ℝ → Scalar Ω), ∀ᶠ δ in 𝓝[>] (0:ℝ),
      Parts l ν b S δ F (y (b-δ*S)) (α δ) (β δ) (a δ) n (u δ) (z δ) (v δ)
        (D δ) (i δ) (o δ) := by
  have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ*S < b :=
    (h0.mul_const S).eventually (gt_mem_nhds (by simpa using hb))
  have h : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ D i o, Parts l ν b S δ F (y (b-δ*S)) (α δ) (β δ)
      (a δ) n (u δ) (z δ) (v δ) D i o := by
    filter_upwards [he,ht,self_mem_nhdsWithin] with δ h hd hδ
    exact h.parts hν hS hδ hf (sub_nonneg.mpr hd.le) (hs δ hδ) (ha δ) (hs' δ)
  obtain ⟨A,hA,ha'⟩ := eventually_iff_exists_mem.mp h
  choose! D i o hpart using ha'
  exact ⟨D,i,o,mem_of_superset hA hpart⟩

set_option maxHeartbeats 1200000 in
theorem geometric_comparison (hthin : ThinVelocity w.mean.dom)
    (hν : 0 < ν) (hS : 0 < S) (hb : 0 < b)
    (hf : MemLp F 2 (volume.restrict (Icc 0 b)))
    (hy : Tendsto (fun δ : ℝ => curl Ω (y (b-δ*S))) (𝓝[>] 0) (𝓝 (curl Ω (y b))))
    {D : ℝ → Drift Ω} {i o : ℝ → ℝ → Scalar Ω} {m : ℝ → ℝ → ℝ}
    (hp : ∀ᶠ δ in 𝓝[>] (0:ℝ), Parts l ν b S δ F (y (b-δ*S)) (α δ) (β δ)
      (a δ) n (u δ) (z δ) (v δ) (D δ) (i δ) (o δ))
    (hm : ∀ᶠ δ in 𝓝[>] (0:ℝ), CurlBound w.mean.dom S (z δ) (m δ))
    (k : Scalar Ω → ℝ → Scalar Ω)
    (hk : ∀ x y δ, ‖k x δ - k y δ‖ ≤ ‖x - y‖)
    (ha : ∀ q : TestSpace Ω, ∃ A : ℝ, 0 ≤ A ∧ (∀ᵐ x ∂volume.restrict Ω, |q.val x| ≤ A) ∧
      (∀ δ t, ∀ y ∈ frontier Ω, |incoming (a δ) S n t * l.scalar.ζ y| ≤ A) ∧
      (∀ δ, ∀ᵐ x ∂volume.restrict Ω, |k q.val δ x| ≤ A))
    (hr : ReversalWindows ν S D (fun t y => outgoing S n t * l.scalar.ζ y)
      (driftSize w.mean.dom m o))
    (hw : ∀ q : TestSpace Ω, TransportWindows ν S D
      (fun δ t y => incoming (a δ) S n t * l.scalar.ζ y) (driftSize w.mean.dom m o) q (k q.val)) :
    ComparisonBounds S m v (fun δ => ‖u δ - curlVelocity w.mean.dom (k (curl Ω (y b)) δ)‖) := by
  let dom := w.mean.dom
  obtain ⟨C₀,R,c',M,B,hR,hc,hM,hB,hbound⟩ := collar_estimate dom hthin hν hS
    (m := m) (o := o) (fun _ _ => rfl)
    (hm.mono fun _ h => ⟨h.1,h.2.mono fun _ hh => hh.1⟩) hr
    (outgoing_bound l.scalar S n) (hp.mono fun _ h => h.2.2.2.1)
  obtain ⟨C,hC₀,hC,hend⟩ := terminal_constant dom.bounded (curlVelocity dom) C₀
  obtain ⟨hstep,hrev⟩ := hbound C hC₀ hC
  refine ⟨C,R,c',M,B,driftSize dom m o,zero_le_one.trans hC,hR,hc,hM,hstep,hrev,?_⟩
  intro η hη
  obtain ⟨ε,hε,ht⟩ := hend η hη
  obtain ⟨q,hq⟩ := (testSpace_dense dom.isOpen).exists_dist_lt (curl Ω (y b)) hε
  have hclose : ‖curl Ω (y b) - q.val‖ < ε := by rwa [dist_eq_norm] at hq
  have hy' := hy.eventually (Metric.ball_mem_nhds _ hε)
  have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hstart : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ*S < b :=
    (h0.mul_const S).eventually (gt_mem_nhds (by simpa using hb))
  have hs : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ h : ℝ → Scalar Ω,
      (∃ W, WallPath (δ*ν) S (D δ) (h+i δ) W (fun t y => incoming (a δ) S n t * l.scalar.ζ y) ∧
        (h+i δ) 0 = q.val) ∧ ‖z δ S - v δ S - h S‖ ≤ ‖curl Ω (y (b-δ*S)) - q.val‖ := by
    filter_upwards [hp,hstart,self_mem_nhdsWithin] with δ h hd hδ
    exact h.smooth hν hS hδ (fastTime_memLp hδ hS.le (sub_nonneg.mpr hd.le) le_rfl hf) q
  obtain ⟨U,hU,hU'⟩ := eventually_iff_exists_mem.mp hs
  choose! H hH using hU'
  obtain ⟨A,hA,hinit,hin,htarget⟩ := ha q
  obtain ⟨hmeas,habs,hpoint⟩ := window_limit dom hν hS hA (hw q) hinit hin htarget
    (u := fun δ => H δ + i δ) (mem_of_superset hU fun δ h => (hH δ h).1)
  refine ⟨2*A,fun δ x => ((H δ S + i δ S - k q.val δ : Scalar Ω) x),hmeas,habs,hpoint,?_⟩
  filter_upwards [hp,hB,hU,hy',self_mem_nhdsWithin] with δ hd hβ hh hyδ hδ
  rw [hd.2.2.2.2]
  refine ht δ (B δ) hδ hβ.1 _ _ _ _ _ _ _ _ _ _ hβ.2 (hH δ hh).2 (hk _ _ δ) ?_ hclose
  rw [← dist_eq_norm]
  exact hyδ

end LocalizedBoundary
