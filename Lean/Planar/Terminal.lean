module

public import Boundary.Standard
public import Planar.Density
public import Boundary.FreeEvolution
public import Boundary.Observations
public import Boundary.Uniform
public import Boundary.Gluing

/-!
# Interior controls and the final free interval

This is the bounded-domain reduction in Proposition 3.3. A single spatial
force acts with a scalar coefficient. Both boundary signals are identically
zero. We use the homogeneous case of the momentum and trace formulation.
The chart in that formulation only parametrizes the zero trace.

The joining calculation adapts Boundary.Gluing for a source that changes
on the early interval. The last evolution depends only on the prescribed
force, even when the scalar coefficient depends on a parameter.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {c : Chart Ω Γ}
variable {ν T b : ℝ} {F G : ℝ → H Ω} {u₀ W : H Ω}

/-- Coefficients have compact support strictly inside the time interval. -/
structure Pulse (b : ℝ) (α : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) α
  compact : HasCompactSupport α
  support : tsupport α ⊆ Ioo 0 b

/-- The only additional force in the interior equation. -/
def load (F : ℝ → H Ω) (W : H Ω) (α : ℝ → ℝ) (t : ℝ) : H Ω :=
  F t + α t • W

theorem load_mem {α : ℝ → ℝ} (ha : Pulse b α)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T))) (W : H Ω) :
    MemLp (load F W α) 2 (volume.restrict (Icc 0 T)) := by
  have hs : HasCompactSupport (fun t => α t • W) :=
    ha.compact.smul_right (f' := fun _ => W)
  have hc : Continuous (fun t => α t • W) := ha.smooth.continuous.smul continuous_const
  exact hf.add (hc.memLp_of_hasCompactSupport hs)

theorem load_tail {α : ℝ → ℝ} (ha : Pulse b α) (F : ℝ → H Ω) (W : H Ω) :
    EqOn (load F W α) F (Icc b T) := by
  intro t ht
  have hz : α t = 0 := Function.notMem_support.mp fun hn =>
    (not_lt.mpr ht.1) (ha.support (subset_tsupport α hn)).2
  simp [load,hz]

/-- The terminal jet of a genuine forced weak solution, with no boundary input. -/
def attainable (c : Chart Ω Γ) (ν b : ℝ) (u₀ : H Ω) (F : ℝ → H Ω)
    (W : H Ω) : Set (X Ω) :=
  {z | ∃ α : ℝ → ℝ, Pulse b α ∧
    Endpoint c ν b u₀ (load F W α) (fun _ => 0) (fun _ => 0) (val Ω z)}

/-- In particular every prescribed smooth pulse generates a solution.
This statement alone gives no approximation property. -/
theorem pulse_solution (dom : Domain Ω Γ) (c : Chart Ω Γ)
    (hν : 0 < ν) (hb : 0 < b) (hx : u₀ ∈ Solenoidal Ω)
    (hf : MemLp F 2 (volume.restrict (Icc 0 b))) (W : H Ω)
    {α : ℝ → ℝ} (ha : Pulse b α) :
    ∃ z : X Ω, Endpoint c ν b u₀ (load F W α) (fun _ => 0) (fun _ => 0) (val Ω z) := by
  obtain ⟨s,h0,w,_,he⟩ := dom.free_solution c hν hb u₀ hx _ (load_mem ha hf W)
  exact ⟨w b,s,h0,(he b ⟨hb,le_rfl⟩).symm⟩

/-- A free segment is unchanged by an alteration of the source before b. -/
def changePast {z : X Ω} (r : Free.Segment c ν b T F z)
    (h : EqOn G F (Icc b T)) : Free.Segment c ν b T G z :=
  { r with
    momentum := by
      intro φ hφ hk hs hd χ hχ hk' hs'
      refine Eq.trans ?_ (r.momentum φ hφ hk hs hd χ hχ hk' hs')
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      simp only [h (Ioo_subset_Icc_self ht)] }

/-- Join the pulse solution to the free solution. The two components of
the time trace (velocity and curl) agree because the jet is unique. -/
theorem join (dom : Domain Ω Γ) (hb : 0 < b) (hbt : b < T)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T))) {z : X Ω}
    (hz : z ∈ attainable c ν b u₀ F W) (r : Free.Segment c ν b T F z)
    {y : X Ω} (hy : r.U T = val Ω y) :
    y ∈ attainable c ν T u₀ F W := by
  obtain ⟨α,ha,s,h0,he⟩ := hz
  let r' := changePast r (load_tail ha F W)
  have hG := load_mem ha hf W
  have hv := (s.value b ⟨hb,le_rfl⟩).trans he
  have hn : (s.u b).val 0 ∈ Solenoidal Ω := hv.symm ▸ val_mem Ω z
  let w : X Ω := ⟨(s.u b).val,(s.u b).property,hn⟩
  have hw : w = z := val_injective dom.isOpen hv
  have hcurl : curl Ω w = s.ω b :=
    (isCurl_iff _ _).mp (s.curl b ⟨hb,le_rfl⟩)
  rw [hw] at hcurl
  have hU := he.trans r'.initial.symm
  have hω := hcurl.symm.trans r'.initial_curl.symm
  have hL := hG.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc le_rfl hbt.le))
  have hR := hG.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc hb.le le_rfl))
  have hzero : tsupport (fun _ : ℝ => (0 : ℝ)) ⊆ Iic b := by simp
  refine ⟨α,⟨ha.smooth,ha.compact,fun t ht =>
    ⟨(ha.support ht).1,(ha.support ht).2.trans hbt⟩⟩,
    Free.concatenate s r' (Free.terminalFormula hb hL) hb.le hbt hR
      hzero hzero hU hω,?_,?_⟩
  · exact (Free.splice_left hb.le s.U r'.U).trans h0
  · exact (Free.splice_right hbt s.U r'.U).trans hy
/-- The compact-family argument needs only the affine balls indexed by
the actual range of the observation, including its zero-dimensional case. -/
def WriteAt (c : Chart Ω Γ) (ν b : ℝ) (u₀ : H Ω) (F : ℝ → H Ω)
    (W : H Ω) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : X Ω →L[ℝ] E) : Prop :=
  ∀ (s : X Ω) (R : P.range →L[ℝ] X Ω) (r : ℝ), 0 < r →
    ∀ η : ℝ, 0 < η →
      ∃ U : C(closedBall (0 : P.range) r, Solenoidal Ω),
        (∀ p, U p ∈ energy Ω '' attainable c ν b u₀ F W) ∧
        (∀ p, ‖U p - energy Ω (s + R p)‖ < η)

set_option maxHeartbeats 1200000 in
/-- Proposition 3.3 for forced Lions evolution. The hypothesis concerns
only approximation in L². No terminal observation or smoothing hypothesis
is part of WriteAt. -/
theorem terminal (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (P : X Ω →L[ℝ] E)
    (hwrite : ∀ b ∈ Ioo (T/2) T, WriteAt c ν b u₀ F W P)
    (v : X Ω) (ε : ℝ) (hε : 0 < ε) :
    ∃ y ∈ attainable c ν T u₀ F W, ‖y-v‖ < ε ∧ P y = P v := by
  have hd := half_pos hT
  have ht := half_lt_self hT
  obtain ⟨S,hs,hseg⟩ := dom.free_interval c hν hd ht hf u₀
  let pre (τ : ℝ) := energy Ω '' attainable c ν (T-τ) u₀ F W
  have hi : DenseRange (ContinuousLinearMap.id ℝ (X Ω)) :=
    fun x => subset_closure ⟨x,rfl⟩
  refine Boundary.terminal_smoothing (ContinuousLinearMap.id ℝ (X Ω)) hi (energy Ω)
    P (T/2) S pre (attainable c ν T u₀ F W)
    (fun _ hτ => hs.continuous dom.curl_bijective hτ)
    (Boundary.short_uniform (energy Ω) S (T/2) hd
      (hs.short dom.curl_bijective hd ht hf)) ?_ ?_ v ε hε
  · rintro τ hτ _ ⟨z,hz,rfl⟩
    obtain ⟨r,hr⟩ := hseg τ hτ z
    exact join dom (sub_pos.mpr (hτ.2.trans ht)) (sub_lt_self T hτ.1) hf hz r hr
  · intro τ hτ s R r hr η hη
    have hb : T-τ ∈ Ioo (T/2) T :=
      ⟨by linarith [hτ.2],sub_lt_self T hτ.1⟩
    exact hwrite _ hb s R r hr η hη

end Planar.Interior
