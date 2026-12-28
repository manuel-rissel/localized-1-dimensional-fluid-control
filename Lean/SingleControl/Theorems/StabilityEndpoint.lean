module

public import SingleControl.Theorems.StabilityFree

/-! # Endpoint convergence in the full spatial energy norm -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set MeasureTheory Filter Topology LocalizedBoundary LocalizedBoundary.Spatial

variable {Ω Γ : Set Plane} {K ν T M s : ℝ} {l : VelocityInterpolation Ω K}
  {ι : Type*} {p : Filter ι} {x : ι → H Ω} {y : H Ω} {Z U : ι → ℝ → H Ω}
  {Y W : ℝ → H Ω} {w : ι → V Ω T} {v : V Ω T}
  {f : ι → Lp (H Ω) 2 (time T)} {F : Lp (H Ω) 2 (time T)}
  {g : ι → Lp (H1 Ω) 2 (time T)} {G : Lp (H1 Ω) 2 (time T)}

/-- A common positive final interval with vanishing drift and wall trace
upgrades convergence at the endpoint to the full V norm. The body force
may vary and need not vanish there. -/
theorem solution_terminal_tendsto (dom : Domain Ω Γ) (hν : 0 < ν)
    (hs : 0 ≤ s) (ht : s < T) (hM : 0 ≤ M)
    (a : ∀ i, Solution l ν (x i) (Z i) (f i) (g i) (w i) (U i))
    (b : Solution l ν y Y F G v W) (hz : ∀ i, Velocity T M (Z i)) (hy : Velocity T M Y)
    (hx : Tendsto x p (𝓝 y)) (hf : Tendsto f p (𝓝 F))
    (hd : Tendsto (fun i => ‖(hz i).distanceProfile hy‖) p (𝓝 0))
    (hg : Tendsto g p (𝓝 G))
    (hZ : ∀ i, ∀ᵐ t ∂volume.restrict (Icc s T), Z i t = 0)
    (hY : ∀ᵐ t ∂volume.restrict (Icc s T), Y t = 0)
    (htr : ∀ i, ∀ᵐ t ∂volume.restrict (Icc s T), g i t = 0)
    (hG : ∀ᵐ t ∂volume.restrict (Icc s T), G t = 0) :
    ∃ (u : ι → X Ω) (u₀ : X Ω), (∀ i, val Ω (u i) = U i T) ∧ val Ω u₀ = W T ∧
      Tendsto u p (𝓝 u₀) := by
  obtain ⟨E,hE⟩ := free_endpoint_map dom hν hs ht
  let t : Icc (0:ℝ) T := ⟨s,hs,ht.le⟩
  have h := (solution_tendsto dom hν (hs.trans ht.le) hM a b hz hy hx hf hd hg).1
  refine ⟨fun i => E ((a i).trajectory t,f i),E (b.trajectory t,F),
    fun i => hE (a i) (hZ i) (htr i),hE b hY hG,?_⟩
  exact (E.continuous.tendsto _).comp ((h.eval_const t).prodMk_nhds hf)

end SingleControl.Cone.Rough
