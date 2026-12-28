module
public import SingleControl.ClearanceBridgeVaryCopies

/-! # Continuous effective controls with both margin and flux parameters -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {A : Type} [TopologicalSpace A]
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

variable {gate : ℝ → ℝ} {u : C(K,A)} {P : Type} [TopologicalSpace P] {r : P → Margin d}

theorem uniform_signal (h : Density gate) (hd : 0 < d) (hr : Continuous r) (a : ℝ)
    {p : P → ℝ} (hp : Continuous p) :
    regularSignal (fun k => JointWall.delay a (padded gate (p k) d (r k))) := by
  let R (i : P × ℝ) := (r i.1).val
  let B (i : P × ℝ) := span d (r i.1)
  let U (i : P × ℝ) := (i.2 - a - R i) / B i
  have cr : Continuous R := (hr.comp continuous_fst).subtype_val
  have cb : Continuous B := continuous_const.sub (continuous_const.mul cr)
  have hb (i) : B i ≠ 0 := (span_pos hd _).ne'
  have cu : Continuous U := ((continuous_snd.sub continuous_const).sub cr).div cb hb
  have cw : Continuous (fun i => p i.1 / B i) := (hp.comp continuous_fst).div cb hb
  refine ⟨fun k => (h.smooth_pad _ _).comp (contDiff_id.sub contDiff_const),
    cw.mul (h.smooth.continuous.comp cu),?_⟩
  have he (i : P × ℝ) : deriv (JointWall.delay a (padded gate (p i.1) d (r i.1))) i.2 =
      p i.1 / B i * (deriv gate (U i) * (1/B i)) := by
    have hu := (((hasDerivAt_id' i.2).sub_const a).sub_const (R i)).div_const (B i)
    have hf := (h.smooth.differentiable (by simp) (U i)).hasDerivAt
    exact ((hf.comp i.2 hu).const_mul (p i.1 / B i)).deriv
  simp_rw [he]
  exact cw.mul (((h.smooth.continuous_deriv (by simp)).comp cu).mul
    (continuous_const.div cb hb))

variable {D : Chart Ω (frontier Ω)} {f : C(K,Drive Ω d)}

variable [pa : GatePair] {m : HarmonicLifts D} (j : TraceLifts m)
  {A B : Margin d × K → ℝ → ℝ}

omit [T2Space K] in
theorem uniform_evolution (hd : 0 < d) (X : C(K,Scalar Ω))
    (hf : ∀ k, ⇑(f k) =ᵐ[time d] fun t => F k (a+t))
    (ha : regularSignal A) (hb : regularSignal B) :
    ∃ Z : C(Margin d × K,Scalar Ω), ∀ r k,
      ∃ s : ScalarSegment j 1 a (a+d) (F k)
        (reconstruction m.mean.dom.curl_bijective (X k)) (A (r,k)) (B (r,k)),
        s.graphBound ∧ Z (r,k) = s.z (a+d) := by
  obtain ⟨V,hV⟩ := joint_evolution j zero_lt_one hd
    (fun i : Margin d × K => reconstruction m.mean.dom.curl_bijective (X i.2))
    (by simp only [curl_reconstruction]; exact X.continuous.comp continuous_snd)
    (fun i => F i.2) ⟨fun i => f i.2,f.continuous.comp continuous_snd⟩
    (fun i => hf i.2) A B ha.1 hb.1 ha.2.1 ha.2.2 hb.2.1 hb.2.2
  exact ⟨V,fun r k => hV (r,k)⟩


end SingleControl.ClearanceBridge.Vary
