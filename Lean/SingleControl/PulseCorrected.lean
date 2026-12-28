module

public import SingleControl.PulseVariableGraph
public import SingleControl.PulseTarget

/-!
# Varying rates and background data at the terminal time

The corrected velocity satisfies an integrated impulse equation.
Its terminal vorticity is also the terminal vorticity of the physical
flow since no packet survives to the endpoint.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 2200000

variable {L δ x y T Δ C K M b : ℝ} {m : ℕ} {A E Γ : Set Plane} {f : Frame L}
  {Y : Plane → Plane} {φ : Fin m → ℝ → ℝ} {d : ListData m}
  {P : Type} [TopologicalSpace P] {B : Program P m} {k : ℕ → P} {v : P}
  {N : ℕ → ℕ} {h : ℕ → ℝ}
  {l : VelocityInterpolation (interior A) K}
  {a : ℕ → Inputs (interior A) T} {r : Inputs (interior A) T}
  {lift : H (interior A)} {z : X (interior A)}

structure Corrected (dom : Domain (interior A) Γ) (f : Frame L) (Y : Plane → Plane)
    (φ : Fin m → ℝ → ℝ) (l : VelocityInterpolation (interior A) K)
    (lift : H (interior A)) (Δ C x : ℝ) (d : ListData m) (n : ℕ) (h : ℝ) (hh : 0 < h)
    (a : Inputs (interior A) T) (ω : Scalar (interior A)) where
  Z : ℝ → Scalar (interior A)
  terminal : Z T = ω
  q : Auxiliary dom T Δ h C (d.slots (n := n) x h hh) Z
  u : V (interior A) T
  eq : q.Equation l a.x u (a.F+a.B u)
  sup : ∀ t ∈ Icc 0 T, ‖recover dom (Z t)‖ ≤ C
  norm : ‖(curl (interior A)).compLpL 2 (time T) u‖ ≤ C
  drift : q.W = lift
  ordinary : q.moved = q.old
  flow : Fin n × Fin m → Flow
  solves : ∀ i, ForSlot f A Y (φ i.2) (d.slots x h hh i) (flow i)
  incoming : ∀ i, ⇑(q.incoming i) =ᵐ[volume.restrict (interior A)]
    flow i (ListData.ending x h i)

theorem Tube.subsequence (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) (hper : ∀ j, Function.Periodic (φ j) L)
    (hs : Solvable f A Y (B.data v) φ δ) (hg : ∀ j, Continuous (B.g v j))
    (hk : ∀ j, TendstoUniformlyOn (fun n => B.g (k n) j) (B.g v j) atTop (Icc x y))
    (hx : 0 ≤ x) (hb : 0 < b) (hy : y < b) (ht' : b < T)
    (ha : ∀ n, (a n).Admissible b M) (hr : r.Admissible b M) (hl : Inputs.Converges a r)
    (h₀ : ∀ n, 0 < h n) (hn : ∀ n, x + N n * h n = y) (ht : Tendsto h atTop (𝓝 0))
    (ω : ℕ → Scalar (interior A))
    (c : ∀ n, Corrected dom f Y φ l lift Δ C x (B.data (k n)) (N n) (h n) (h₀ n) (a n) (ω n))
    (hz : Target tube Y φ (B.data v) x y l r z) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun n => reconstruction dom.curl_bijective (ω (σ n))) atTop (𝓝 z) := by
  have hT := hb.le.trans ht'.le
  obtain ⟨D,hd,_,hi⟩ := tube.variable_prefix hY hφ hper hs hg hk hx hT h₀ hn ht
    (fun n => (c n).q) (fun n => (c n).sup)
    (fun n => (c n).drift.trans (c 0).drift.symm) (fun n => (c n).ordinary)
    (fun n => (c n).flow) (Eventually.of_forall fun n => (c n).solves)
    (Eventually.of_forall fun n => (c n).incoming)
  obtain ⟨G,hG⟩ := effective_exists (d := B.data v) (D := D) (T := T) (x := x) (y := y) hg
  have hl' := Auxiliary.variable_identify (fun n => (c n).q) (fun n => (c n).u)
    (fun n => (c n).eq) hl.initial (hl.weak dom (fun n => (c n).norm)) hT hr.initial
    (fun n => (c n).sup) (fun n => (c n).norm) G (by
      intro w t h
      rw [hG.integral w h]
      exact hi t h _ _)
  obtain ⟨σ,w,hσ,hv,_,W,hw⟩ := hl'
  have hend (n : ℕ) (i : Fin (N n) × Fin m) :
      ((B.data (k n)).slots x (h n) (h₀ n) i).stop ≤ b := by
    obtain ⟨i,j⟩ := i
    exact ((ListData.interval_subset (h₀ n) (hn n).le i
      (ListData.end_mem x (h₀ n) i j)).2).trans hy.le
  obtain ⟨z',hz',hlim⟩ := Auxiliary.variable_terminal (I := fun n => Fin (N (σ n)) × Fin m)
    (p := fun n => (B.data (k (σ n))).slots x (h (σ n)) (h₀ (σ n)))
    (fun n => (c (σ n)).q) (fun n => (c (σ n)).u)
    (fun n => (c (σ n)).eq) (hl.body.comp hσ.tendsto_atTop) (fun n => (c (σ n)).sup)
    hb ht' hy (fun n => hend (σ n)) (fun n => (ha (σ n)).free) hr.free hG hw hv
  have he := Target.unique dom hY hφ hper hs hT hr.bounded hz
    (z' := z') ⟨D,G,w,W,hd,hG,hw,hz'⟩
  subst z'
  exact ⟨σ,hσ,hlim.congr' (Eventually.of_forall fun n =>
    congrArg (reconstruction dom.curl_bijective) (c (σ n)).terminal)⟩

end SingleControl.Pulse.Cartesian
