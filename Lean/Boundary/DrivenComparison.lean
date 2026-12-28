module
public import Boundary.DriftPullback
public import Boundary.MotionMultiplier
public import Boundary.DriftSolve
public import Boundary.ControlledEvolution
public import Boundary.BalanceTube

/-!
# The two auxiliary equations along the controlled velocity

The first scalar starts from the vorticity at the beginning of the
compressed interval. The second starts from zero. Both feel the same
prescribed force and are transported by the same scaled velocity.
-/
@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial Filter MeasureTheory
open scoped Topology

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {w : HarmonicLifts c} {l : TraceLifts w}
  {ν b S δ : ℝ} {F : ℝ → H Ω} {x : X Ω} {α β : ℝ → ℝ}

/-- Physical endpoint and two fast-time scalars belonging to a single motion. -/
def Matched (l : TraceLifts w) (ν b S δ : ℝ) (F : ℝ → H Ω)
    (x : X Ω) (α β : ℝ → ℝ) (u : H Ω) (z v : ℝ → Scalar Ω) : Prop :=
  ∃ s : ScalarSegment l ν (b-δ*S) b F x α β, s.graphBound ∧
    val Ω (reconstruction w.mean.dom.curl_bijective (s.z b)) = u ∧
    ∃ (D : ℝ → Scalar Ω →L[ℝ] H Ω) (G V : ℝ → H Ω),
      (∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), ∀ f : Scalar Ω, ∀ᵐ y ∂volume.restrict Ω,
        D t f y = f y • ((δ • (l.motion α β s.z (fastTime b S δ t)).val 0 : H Ω) y)) ∧
      WeakDirichlet ν b S δ F D z G ∧ z 0 = curl Ω x ∧
      WeakDirichlet ν b S δ F D v V ∧ v 0 = 0

theorem ScalarSegment.compare (s : ScalarSegment l ν (b-δ*S) b F x α β)
    (hg : s.graphBound) (hν : 0 < ν) (hS : 0 < S) (hδ : 0 < δ)
    (ha : Continuous α) (hb : Continuous β)
    (hf : MemLp (fun t => F (fastTime b S δ t)) 2 (volume.restrict (Icc 0 S))) :
    ∃ z v, Matched l ν b S δ F x α β
      (val Ω (reconstruction w.mean.dom.curl_bijective (s.z b))) z v := by
  obtain ⟨G,hm,he⟩ := hg
  obtain ⟨M,hM,hE⟩ := l.motion_multiplier ha hb hm he
  obtain ⟨D,hD,hd⟩ := drift_pullback s hδ hS M hM hE
  have sol := w.mean.dom.drift_solution hν hS hδ F hf D hD (hd.mono fun _ ht => ht.1)
  obtain ⟨z,Z,hz,h₀⟩ := sol (curl Ω x)
  obtain ⟨v,V,hv,h₁⟩ := sol 0
  exact ⟨z,v,s,⟨G,hm,he⟩,rfl,D,Z,V,hd.mono fun _ ht => ht.2,hz,h₀,hv,h₁⟩

/-- Choose both scalars along an arbitrary sequence of parameters,
keeping the prescribed continuous endpoint family. -/
theorem matched_family {a d : ℝ → ℝ → ℝ} {u : ℝ → H Ω} (y : ℝ → X Ω)
    (hν : 0 < ν) (hS : 0 < S) (hb : 0 < b)
    (hf : MemLp F 2 (volume.restrict (Icc 0 b)))
    (hs : ∀ᶠ δ in 𝓝[>] (0:ℝ), Continuous (a δ) ∧ Continuous (d δ) ∧
      ∃ s : ScalarSegment l ν (b-δ*S) b F (y (b-δ*S)) (a δ) (d δ),
        s.graphBound ∧ val Ω (reconstruction w.mean.dom.curl_bijective (s.z b)) = u δ) :
    ∃ z v : ℝ → ℝ → Scalar Ω, ∀ᶠ δ in 𝓝[>] (0:ℝ), Matched l ν b S δ F (y (b-δ*S)) (a δ) (d δ)
      (u δ) (z δ) (v δ) := by
  have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ*S < b :=
    (h0.mul_const S).eventually (gt_mem_nhds (by simpa using hb))
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ z v, Matched l ν b S δ F (y (b-δ*S))
      (a δ) (d δ) (u δ) z v := by
    filter_upwards [hs,ht,self_mem_nhdsWithin] with δ h hd hδ
    obtain ⟨ha,hb',s,hg,hu⟩ := h
    rw [← hu]
    exact s.compare hg hν hS hδ ha hb'
      (fastTime_memLp hδ hS.le (sub_nonneg.mpr hd.le) le_rfl hf)
  obtain ⟨A,hA,ha⟩ := eventually_iff_exists_mem.mp he
  choose! z v h using ha
  exact ⟨z,v,mem_of_superset hA h⟩

end LocalizedBoundary
