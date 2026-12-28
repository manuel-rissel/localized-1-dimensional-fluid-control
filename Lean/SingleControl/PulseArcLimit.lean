module
public import SingleControl.PulseArcValues

/-! # Convergence from the wall data, displacements and incoming cell moments -/

@[expose] public noncomputable section
namespace SingleControl.PulseRestart.Arc
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open SingleControl.ImpulseGeneral SingleControl.ImpulseData
open SingleControl.ImpulseGeneral.ExtensionBounds (jet jet_path)
open Planar.WallData (Wall)
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ} {c : Wall dom}
  {T b d M B δ : ℝ} {q : ℝ → ℝ} {f : Frame c.L} {tube : Tube f A E δ}
  {s : Switched.Stream} {v : H1 (interior A)}
variable {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
variable {u : Series c T b M d q h p}
open SingleControl.AppendixWall (Correction)
variable {a : Bounds u f s v B} {hc : c.path = f.point}
  {η : Type} [Fintype η] {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {J₀ : E₀ →ₗ[ℝ] H (interior A)} {Y₀ : E₀} {z : Lp E₀ 2 (time T)} {Z : Correction c.L T}
variable [FiniteDimensional ℝ E₀]

/-- The graph-norm limit for the prescribed force, trace G + D and drift
aY + Γ. A realization consists of the original equations, jump laws and
physical data identities. Existence is part of the assertion. -/
def Terminal (a : Bounds u f s v B) (tube : Tube f A E δ) (hc : c.path = f.point)
    {K : ℝ} (l : VelocityInterpolation (interior A) K)
    (J₀ : E₀ →ₗ[ℝ] H (interior A)) (z : Lp E₀ 2 (time T)) (Z : Correction c.L T) : Prop :=
  let j := a.family tube hc
  (∃ P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T,
    ∃ r : ∀ n, j.State l (P n) n,
    ∀ n, Realizes (j.data n) (j.passive n) (j.initial n) (r n)) ∧
  ∃ H₀ D w U y, Multiplies T (fun t => u.limit t • v.val 0 + J₀ (z t)) H₀ ∧
    Transported D H₀ ∧
    Path l 1 (recover dom u.start) w (load tube dom u.force
      (ExtensionBounds.signal c u.wr T + Z) + D w) U ∧ val (interior A) y = U T ∧
    ∀ (P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T)
      (r : ∀ n, j.State l (P n) n),
      (∀ n, Realizes (j.data n) (j.passive n) (j.initial n) (r n)) →
        (∀ᶠ n in atTop, val (interior A) (strongValue (interior A) ((r n).U T)) = (r n).U T) ∧
        Tendsto (fun n => strongValue (interior A) ((r n).U T)) atTop (𝓝 y)

theorem Moments.terminal {K : ℝ} (l : VelocityInterpolation (interior A) K)
    (w : Moments a tube hc η J₀ Y₀ z Z) : Terminal a tube hc l J₀ z Z := by
  have he := common_limit l w.limits a.positive (gap_mem u.separated) u.positive u.before
  refine ⟨he.1,?_⟩
  refine he.2.elim fun H₀ h₁ => h₁.elim fun D h₂ => h₂.elim fun W h₃ =>
    h₃.elim fun U h₄ => h₄.elim fun y hy => ?_
  exact ⟨H₀,D,W,U,y,w.multiplier hy.1,hy.2⟩

/-- Choose the harmonic lift, bounds and solutions independently of the
moment tests. Any admissible test expansions and moment limits then give
the asserted physical endpoint for every solution of the prescribed train. -/
def Result (u : Series c T b M d q h p)
    (tube : Tube f A E δ) (hc : c.path = f.point) : Prop :=
    ∃ (s : Switched.Stream) (v : H1 (interior A)) (B : ℝ) (a : Bounds u f s v B)
      (K : ℝ) (l : VelocityInterpolation (interior A) K),
      Planar.WallData.IsPotential dom (Planar.WallData.normal dom s.ψ) v ∧
      (∀ r, Planar.WallData.normal dom s.ψ (f.point r) = q r) ∧
      (∀ n t r, AppendixWall.normalSignal dom s (NormalProfile.amplitude q (u.coefficient n))
        t (f.point r) = u.normal n t r) ∧
      (∀ n i t r, (a.family tube hc).scalar n i t (f.point r) = (u.plan n).scalar i t r) ∧
      (∃ P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T,
        ∃ r : ∀ n, (a.family tube hc).State l (P n) n,
        ∀ n, Realizes ((a.family tube hc).data n) ((a.family tube hc).passive n)
          (u.initial n) (r n)) ∧
      ∀ (η : Type) [Fintype η] (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
        [FiniteDimensional ℝ W] (J : W →ₗ[ℝ] H (interior A)) (Y : W)
        (Γ₀ : Lp W 2 (time T)) (D : Correction c.L T),
        Moments a tube hc η J Y Γ₀ D → Terminal a tube hc l J Γ₀ D

theorem Series.pulse_convergence (u : Series c T b M d q h p)
    (tube : Tube f A E δ) (hc : c.path = f.point)
    (hf : ∀ n, M^2 * h n ≤ d/2) : Result u tube hc := by
  unfold Result
  refine (u.bounds tube hf).elim fun s hs => hs.elim fun v hv => hv.elim fun B hB =>
    hB.elim fun a => ?_
  refine dom.velocity_interpolation.elim fun K hK => hK.elim fun l => ?_
  refine ⟨s,v,B,a,K,l,a.normal.potential,a.normal.trace tube,a.trace tube,
    a.scalar hc,(a.family tube hc).realized l,?_⟩
  intro η _ W _ _ _ J Y Γ₀ D w
  exact w.terminal l

end SingleControl.PulseRestart.Arc
