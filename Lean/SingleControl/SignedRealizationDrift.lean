module
public import SingleControl.SignedRealizationSpatial

/-! # Rescaled physical drift for each signed two-cut word -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Law p} {F : Finset (Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {q : Window B U u} {e : Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}

variable {H₀ : Set ℝ} {V₀ : ℝ}

variable {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)} {J : Plane → Prop}

variable {r₀ : ℝ} {o : OutsideData m q e a r₀}

variable {ξ H₁ : ℝ}

variable {ι : Type} {A₀ : ι → ℝ → ℝ} {μ₀ : ℝ → ℝ} {C₀ : Inlet.Fibre p t → Prop}

variable {ψ φ : ℝ → ℝ}

variable {b₁ : ℝ → ℝ} {p₁ : Calibration.Preparation b₁}
  {r₁ R₁ gain B₁ B₂ O : ℝ} {V : Plane → Plane}

variable {z₀ z₁ : ℝ → Plane} {v₀ v₁ : Plane}

def probe_sum (dom : Domain Ω Γ) (p : Densities c) {I : Law p} (b : Coeff I) (x : Plane) :=
  (b.map (fun k => k.2 • (motion dom p k.1).Z x)).sum

theorem FirstOrder.probes (hz : FirstOrder x v₀ z₀) (dom : Domain Ω Γ) (p : Densities c) {I : Law p}
    (b : Coeff I) :
    FirstOrder x (v₀ + probe_sum dom p b x) (fun h => probeWalk dom p h b (z₀ h)) := by
  induction b generalizing v₀ z₀ with
  | nil =>
    rw [probe_sum,List.map_nil,List.sum_nil,add_zero]
    exact hz
  | cons e b ih =>
    rcases e with ⟨k,r⟩
    have he := ih (hz.ordinary (probeFlow dom p k) (motion dom p k).smooth.continuous r)
    simp only [probe_sum,List.map_cons,List.sum_cons,← add_assoc]
    exact he

def velocity (dom : Domain Ω Γ) (p : Densities c) {I : Law p} {F : Finset (Probe I)} (b : ↥F → ℝ) (x : Plane) :=
  ∑ k, (-b k) • (motion dom p k.val).Z x

theorem sum_advance (dom : Domain Ω Γ) (p : Densities c) {I : Law p} {F : Finset (Probe I)} (b : ↥F → ℝ) (T : ℝ) (x : Plane) :
    probe_sum dom p (times T (advancing b)) x = T • velocity dom p b x := by
  simp only [probe_sum,times,advancing,velocity,List.map_map,Function.comp_def,
    Finset.sum_map_toList,Finset.smul_sum,smul_smul,mul_comm T]

/-- Both cuts act forward. The mixed probe list carries negative times
because the measured generators are the ones for the reversed pass. -/
def drift (dom : Domain Ω Γ) (m : Cut.OutwardLift p Y) (α : ℝ) (b : ↥F → ℝ)
    (T gain : ℝ) (x : Plane) :=
  gain • T • ((α+1) • m.Z x + velocity dom p b x)

theorem drift_smooth (dom : Domain Ω Γ) (m : Cut.OutwardLift p Y) (α : ℝ) (b : ↥F → ℝ)
    (T gain : ℝ) : ContDiff ℝ ∞ (drift dom m α b T gain) := by
  have hv : ContDiff ℝ ∞ (velocity dom p b) :=
    ContDiff.sum fun k _ => (contDiff_const (c := -b k)).smul (motion dom p k.val).smooth
  exact (contDiff_const (c := gain)).smul ((contDiff_const (c := T)).smul
    (((contDiff_const (c := α+1)).smul m.smooth).add hv))

theorem drift_limit (dom : Domain Ω Γ) (m : Cut.OutwardLift p Y) (w : Wall L U)
    (band : Band f Ω E δ R) (W G : List (Leg U)) (α : ℝ) (b : ↥F → ℝ)
    (T : ℝ) (hx : x ∈ Ω) :
    FirstOrder x (drift dom m α b T 1 x) (fun h => delivery dom m
      (W.map (w.program band dom h)) (G.map (w.program band dom h)) α b T h x) := by
  have h₁ := (FirstOrder.const x).waves w W band dom hx
  have h₂ := h₁.ordinary m.flow m.smooth.continuous (α*T)
  have h₃ := FirstOrder.probes h₂ dom p (times T (advancing b))
  simp only [push_advance,sum_advance,zero_add] at h₃
  have h₄ := h₃.waves w G band dom hx
  have h₅ := h₄.ordinary m.flow m.smooth.continuous T
  rw [drift,one_smul,smul_add,smul_smul,mul_add,mul_one,add_smul,mul_comm T α,add_right_comm]
  exact h₅

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Law p} {F : Finset (Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {q : Window B U u} {e : Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}

variable {H₀ : Set ℝ} {V₀ : ℝ}

variable {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)} {J : Plane → Prop}

variable {r₀ : ℝ} {o : OutsideData m q e a r₀}

variable {ξ H₁ : ℝ}

variable {ι : Type} {A₀ : ι → ℝ → ℝ} {μ₀ : ℝ → ℝ} {C₀ : Inlet.Fibre p t → Prop}

variable {ψ φ : ℝ → ℝ}

variable {b₁ : ℝ → ℝ} {p₁ : Calibration.Preparation b₁}
  {r₁ R₁ gain B₁ B₂ O : ℝ} {V : Plane → Plane}

variable {z₀ z₁ : ℝ → Plane} {v₀ v₁ : Plane}

open MeasureTheory
variable {A' S : Set Plane} {ξ₀ : Plane → ℝ} {V₀' : Plane → Plane}
  {hs₀ : ℕ → ℝ} {S₀ D₀ : ℕ → Set Plane} {F₀ : ℕ → Plane → Plane}

theorem rescaled_drift (dom : Domain Ω Γ) (m : Cut.OutwardLift p Y) (w : Wall L U)
    (band : Band f Ω E δ R) (W G : List (Leg U)) (α : ℝ) (b : ↥F → ℝ)
    (T : ℝ) (hx : x ∈ Ω) (hg : 0 < gain)
    (hh : ∀ n, 0 < hs₀ n) (ht : Tendsto hs₀ atTop (𝓝 0)) :
    Tendsto (fun n => (hs₀ n)⁻¹ • (delivery dom m
      (W.map (w.program band dom (gain*hs₀ n))) (G.map (w.program band dom (gain*hs₀ n)))
      α b T (gain*hs₀ n) x - x)) atTop (𝓝 (drift dom m α b T gain x)) := by
  have h₁ : Tendsto (fun n => gain*hs₀ n) atTop (𝓝[>] 0) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.const_mul gain,
      Eventually.of_forall fun n => mul_pos hg (hh n)⟩
  have h₂ := drift_limit dom m w band W G α b T hx
  have h₃ := (show Tendsto _ _ _ from h₂).comp h₁
  have h₄ := h₃.const_smul gain
  rw [show gain • drift dom m α b T 1 x = drift dom m α b T gain x by rw [drift,one_smul];rfl] at h₄
  apply h₄.congr
  intro n
  simp only [Function.comp_apply,smul_smul,mul_inv,mul_inv_cancel_left₀ hg.ne']

variable {c : Arcs (interior A') Γ} {p : Densities c} {dom : Domain (interior A') Γ}
  {Y : H (interior A')} {m : Cut.OutwardLift p Y} {B : Inlet.Band p t}
  {C₀ : Inlet.Fibre p t → Prop} {I : Law p} {F : Finset (Probe I)} {b₀ : ↥F → ℝ}

theorem applied_expansion (tube : Tube f A' E δ) (band : Band f (interior A') E δ R)
    {W G : List (Leg U)} (hg : 0 < gain)
    (hh : ∀ n, 0 < hs₀ n) (ht : Tendsto hs₀ atTop (𝓝 0))
    (d : ∀ n, Applied dom p I Y f θ B K C₀ m
      (W.map (w.program band dom (gain*hs₀ n))) (G.map (w.program band dom (gain*hs₀ n)))
      α b₀ τ T (gain*hs₀ n) H₁ N) :
    Calibration.Expansion A' hs₀
      (fun n => twoSurvivors dom m
        (W.map (w.program band dom (gain*hs₀ n))) (G.map (w.program band dom (gain*hs₀ n)))
        α b₀ T (gain*hs₀ n))
      (fun n => delivery dom m
        (W.map (w.program band dom (gain*hs₀ n))) (G.map (w.program band dom (gain*hs₀ n)))
        α b₀ T (gain*hs₀ n))
      (drift dom m α b₀ T gain) := by
  refine expansion_of_displacement (C := H₁*gain) (D₀ := fun n => (d n).v.active)
    tube hh ht ?_ ?_ ?_ (drift_smooth dom m α b₀ T gain).continuous
    (fun x hx => rescaled_drift dom m w band W G α b₀ T hx hg hh ht)
  · intro n
    rw [mul_assoc]
    exact (d n).executes.step
  · intro n
    have he := (d n).executes.moves.stays
    rw [band.regular] at he
    exact he
  intro n
  rw [mul_assoc]
  exact (d n).thin

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Law p} {F : Finset (Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {q : Window B U u} {e : Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}

variable {H₀ : Set ℝ} {V₀ : ℝ}

variable {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)} {J : Plane → Prop}

variable {r₀ : ℝ} {o : OutsideData m q e a r₀}

variable {ξ H₁ : ℝ}

variable {ι : Type} {A₀ : ι → ℝ → ℝ} {μ₀ : ℝ → ℝ} {C₀ : Inlet.Fibre p t → Prop}

variable {ψ φ : ℝ → ℝ}

variable {b₁ : ℝ → ℝ} {p₁ : Calibration.Preparation b₁}
  {r₁ R₁ gain B₁ B₂ O : ℝ} {V : Plane → Plane}

variable {z₀ z₁ : ℝ → Plane} {v₀ v₁ : Plane}

open MeasureTheory
variable {A' S : Set Plane} {ξ₀ : Plane → ℝ} {V₀' : Plane → Plane}
  {hs₀ : ℕ → ℝ} {S₀ D₀ : ℕ → Set Plane} {F₀ : ℕ → Plane → Plane}

theorem drift_multiplier (dom : Domain Ω Γ) (m : Cut.OutwardLift p Y) (α : ℝ)
    (b : ↥F → ℝ) (gain : ℝ) :
    ∃ C ≥ 0, ∀ T ≥ 0, ∃ M : Scalar Ω →L[ℝ] H Ω, ‖M‖ ≤ C*T ∧
      ∀ z, ⇑(M z) =ᵐ[volume.restrict Ω] fun x => z x • vector (drift dom m α b T gain x) := by
  obtain ⟨N,hN⟩ := continuous_multiplier dom (drift_smooth dom m α b 1 gain).continuous
  refine ⟨‖N‖,norm_nonneg _,fun T ht => ⟨T • N,?_,?_⟩⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,mul_comm]
  intro z
  filter_upwards [Lp.coeFn_smul T (N z),hN z] with x hx hz
  have hf : drift dom m α b T gain x = T • drift dom m α b 1 gain x := by
    rw [drift,drift,one_smul,smul_comm]
  rw [smul_apply,hx,Pi.smul_apply,hz,hf,
    show vector (T • drift dom m α b 1 gain x) = T • vector (drift dom m α b 1 gain x)
      from map_smul vectorEquiv T _,smul_comm]

end

end SingleControl.SignedRealization
