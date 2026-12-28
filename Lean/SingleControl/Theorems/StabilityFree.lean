module

public import SingleControl.Theorems.StabilityLimit
public import SingleControl.ConeFreeInterval
import SingleControl.FreeEvolutionSmoothing

/-!
# Strong endpoint stability on a common final free interval

The endpoint factors through the continuous kinetic energy value at the
restart time and the given body force. The restarted evolution is uniquely
identified with the delayed free solution.
-/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set MeasureTheory Filter Topology LocalizedBoundary LocalizedBoundary.Spatial

variable {Ω Γ : Set Plane} {ν T s : ℝ}

/-- One continuous map of the restart data recovers the strong terminal
velocity for every rough wall solution whose inputs vanish on [s,T]. -/
theorem free_endpoint_map (dom : Domain Ω Γ) (hν : 0 < ν) (hs : 0 ≤ s) (ht : s < T) :
    ∃ E : C(↥(Solenoidal Ω) × Lp (H Ω) 2 (time T), X Ω),
      ∀ {K : ℝ} {l : VelocityInterpolation Ω K} {x : H Ω} {Z U : ℝ → H Ω}
        {w : V Ω T} {f : Lp (H Ω) 2 (time T)} {g : Lp (H1 Ω) 2 (time T)}
        (a : Solution l ν x Z f g w U),
        (∀ᵐ t ∂volume.restrict (Icc s T), Z t = 0) →
        (∀ᵐ t ∂volume.restrict (Icc s T), g t = 0) →
        val Ω (E (a.trajectory ⟨s,hs,ht.le⟩,f)) = U T := by
  have hb : T-s ∈ Ioc (0:ℝ) T := ⟨sub_pos.mpr ht,sub_le_self _ hs⟩
  obtain ⟨D,hD⟩ := FreeEvolution.smoothing dom hb hν le_rfl
  let P := ↥(Solenoidal Ω) × Lp (H Ω) 2 (time T)
  let j (p : P) : FreeEvolution.Parameters Ω (FreeEvolution.Energy Ω) ν ν T :=
    (p.1,⟨ν,le_rfl,le_rfl⟩,p.2)
  have hj : Continuous j := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  let E : C(P, X Ω) := ⟨fun p => D (s,T,j p),
    D.continuous.comp (continuous_const.prodMk (continuous_const.prodMk hj))⟩
  refine ⟨E,?_⟩
  intro K l x Z U w f g a hz hg
  let p : P := (a.trajectory ⟨s,hs,ht.le⟩,f)
  obtain ⟨q,hq⟩ := a.restart hs ht.le le_rfl hz hg
  obtain ⟨r,hr⟩ := hD s T hs ht.le le_rfl (j p) f EventuallyEq.rfl
  have hf : MemLp (fun t => f (s+t)) 2 (time (T-s)) :=
    ((Lp.memLp f).mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc hs le_rfl)))
      |>.comp_measurePreserving (EnergyVelocity.restart_measure s T)
  have he := (r.unique q dom hν hf).1 (right_mem_Icc.mpr hb.1.le)
  have h := (hr (T-s) ⟨le_rfl,le_rfl⟩).trans he
  simp only [hq.1,add_sub_cancel] at h
  exact h

end SingleControl.Cone.Rough
