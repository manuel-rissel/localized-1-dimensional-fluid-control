module

public import Boundary.TerminalValue
public import Boundary.FreeSolution
public import Boundary.StrongEvolution
public import Boundary.TimeRestart

/-!
# Free motion before the controlled interval

Choose a single forced solution from the initial velocity. Every
positive-time restriction supplies an endpoint with both controls zero.
Strong continuity at the limiting start time then allows the start of
the controlled interval to move.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology

variable {Ω Γ : Set Plane} {ν b : ℝ}

def FreePrefix (c : Chart Ω Γ) (ν b : ℝ) (x : H Ω) (F : ℝ → H Ω)
    (w : ℝ → X Ω) : Prop :=
  ContinuousOn w (Ioc 0 b) ∧
    ∀ t ∈ Ioc 0 b, Endpoint c ν t x F (fun _ => 0) (fun _ => 0) (val Ω (w t))

theorem Domain.free_prefix (h : Domain Ω Γ) (c : Chart Ω Γ) (hν : 0 < ν)
    (hb : 0 < b) (x : H Ω) (hx : x ∈ Solenoidal Ω) (F : ℝ → H Ω)
    (hf : MemLp F 2 (volume.restrict (Icc 0 b))) : ∃ w, FreePrefix c ν b x F w := by
  obtain ⟨a⟩ := h.exists_energy_velocity hb hν x hx F hf
  have he := h.strong_evolution hν
  refine ⟨fun t => strongValue Ω (a.U t),a.strong_continuous h he hf,?_⟩
  intro t ht
  obtain ⟨u,hu,_⟩ := a.restrict_time ht.2
  have hf' := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right ht.2))
  rw [a.strong_value h he hf t ht,← hu]
  exact u.endpoint h he hf' c

theorem FreePrefix.start {c : Chart Ω Γ} {x : H Ω} {F : ℝ → H Ω} {w : ℝ → X Ω}
    (hw : FreePrefix c ν b x F w) (hb : 0 < b) {S : ℝ} (hS : 0 < S) :
    Tendsto (fun δ : ℝ => w (b-δ*S)) (𝓝[>] 0) (𝓝 (w b)) := by
  have h0 : Tendsto (fun δ : ℝ => b-δ*S) (𝓝[>] 0) (𝓝 b) := by
    have hd : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul,sub_zero] using (hd.mul_const S).const_sub b
  apply (hw.1 b ⟨hb,le_rfl⟩).tendsto.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨h0,?_⟩
  filter_upwards [h0.eventually (lt_mem_nhds hb),self_mem_nhdsWithin] with δ hδ hd
  exact ⟨hδ,sub_le_self b (mul_nonneg (le_of_lt hd) hS.le)⟩

end LocalizedBoundary
