module
public import Boundary.PulseTrack
public import Boundary.GrazingWall

/-!
# Transverse crossings of the pulse trajectories

Area preservation excludes the null sets of grazing orbits at the
start of every leg. A wall contact then lies strictly inside a leg,
where the change to displacement time has nonzero derivative.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Spatial Switched Set MeasureTheory Filter
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Chart Ω Γ}

omit spatialPair in
private theorem crossing_leg {X : Plane → Plane} {A d : ℝ} (g : Generator X A)
    {γ : ℝ → Plane} (hγ : Differentiable ℝ γ) {θ : ℝ → ℝ} (hθ : Differentiable ℝ θ)
    {p : Plane} (hp : ∀ t : ℝ, g.Φ t p ∈ frontier Ω →
      Generator.Transverse Ω X (g.Φ t p))
    (hd : d ≠ 0) (hleg : ∀ r ∈ Icc (0:ℝ) 1, γ (θ r) = g.Φ (d * travel r) p)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (hit : γ (θ r) ∈ frontier Ω) :
    ∃ ρ : Plane → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ᶠ y in 𝓝 (γ (θ r)), y ∈ Ω ↔ ρ y < 0) ∧
      HasDerivAt (ρ ∘ γ) (deriv (ρ ∘ γ) (θ r)) (θ r) ∧ deriv (ρ ∘ γ) (θ r) ≠ 0 := by
  have he := hleg r (Ioo_subset_Icc_self hr)
  obtain ⟨ρ,hρ,hΩ,hX⟩ := hp (d * travel r) (he ▸ hit)
  rw [← he] at hΩ
  have hD := hρ.differentiable (by simp)
  have h := (hD.comp hγ (θ r)).hasDerivAt
  refine ⟨ρ,hρ,hΩ,h,?_⟩
  have hd' := (displacement_derivative Profiles.ρ_smooth.continuous r).const_mul d
  have hc : HasDerivAt (γ ∘ θ) ((d * (5/4 * Profiles.ρ r)) • X (g.Φ (d * travel r) p)) r :=
    ((g.curve p (d * travel r)).scomp (g₁ := fun t => g.Φ t p) r hd').congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem hr).mono fun u hu => hleg u (Ioo_subset_Icc_self hu))
  have heq := (h.comp r (hθ r).hasDerivAt).unique ((hD _).hasFDerivAt.comp_hasDerivAt r hc)
  change fderiv ℝ ρ (g.Φ (d * travel r) p) (X (g.Φ (d * travel r) p)) ≠ 0 at hX
  rw [he,map_smul,smul_eq_mul] at heq
  intro hzero
  rw [hzero,zero_mul] at heq
  exact (mul_ne_zero (mul_ne_zero hd (mul_pos (by norm_num) (Profiles.ρ_pos r hr)).ne') hX)
    heq.symm

theorem pulse_transverse (w : HarmonicLifts c) {S : ℝ} {n : ℕ} (hS : 0 < S) (hn : 0 < n) :
    ∀ᵐ x ∂volume.restrict Ω,
      let γ := fun t => (pulseFlow w S n hS hn).move S t x
      (∀ j < n, ∀ k : ℕ, k ≤ 3 → γ (cycleTime S S 1 n j k) ∉ frontier Ω) ∧
      ∀ t ∈ Icc 0 S, γ t ∈ frontier Ω →
        ∃ ρ : Plane → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ᶠ y in 𝓝 (γ t), y ∈ Ω ↔ ρ y < 0) ∧
          HasDerivAt (ρ ∘ γ) (deriv (ρ ∘ γ) t) t ∧ deriv (ρ ∘ γ) t ≠ 0 := by
  let F := (w.switched (w.pullbacks S)).fields
  let P (i : ℕ × ℕ) := (pulseFlow w S n hS hn).move S (cycleTime S S 1 n i.1 i.2)
  have hp : ∀ i, MeasurePreserving (P i) := fun i => pulse_area w hS hn S _
  have ha := Generator.transverse_legs w.mean.dom (Y := fun _ => F.X) (M := fun _ => F.A)
    (fun _ => F.first) P hp
  have hb := Generator.transverse_legs w.mean.dom (Y := fun _ => F.Y) (M := fun _ => F.A)
    (fun _ => F.second) P hp
  apply ae_restrict_of_ae
  filter_upwards [ha,hb] with x h₁ h₂
  intro γ
  refine ⟨fun j _ k _ => (h₁ (j,k)).1,?_⟩
  intro t ht hit
  obtain ⟨j,hj,z,hz,rfl⟩ := cover_cycles hS hn ht
  let τ := cycleTime S S 1 n j
  have hτ : Differentiable ℝ τ := by unfold τ cycleTime; fun_prop
  have hγ : Differentiable ℝ γ :=
    ((pulseFlow w S n hS hn).smooth.differentiable (by simp)).comp
      (((differentiable_const S).prodMk differentiable_id).prodMk (differentiable_const x))
  have htr : CycleTrack F.system.motion (S/n) (fun r => γ (τ r)) := pulse_track w hS hn S x j hj
  have hne (k : ℕ) : z ≠ (k:ℝ) := by
    intro e
    rw [e] at hit
    exact (h₁ (j,k)).1 hit
  have h₀ := hne 0
  have ha₁ := hne 1
  have ha₂ := hne 2
  have ha₃ := hne 3
  norm_num at h₀ ha₁ ha₂ ha₃
  have hd : 0 < S / n := div_pos hS (Nat.cast_pos.mpr hn)
  have hd' : -(S / n / 5) ≠ 0 := neg_ne_zero.mpr (div_pos hd (by norm_num)).ne'
  by_cases hz₁ : z ≤ 1
  · have H := (h₁ (j,0)).2
    rw [show P (j,0) x = γ (τ 0) by simp only [P,γ,τ,Nat.cast_zero]] at H
    exact crossing_leg F.first hγ hτ H hd.ne' htr.first
      (r := z) ⟨lt_of_le_of_ne hz.1 (Ne.symm h₀),lt_of_le_of_ne hz₁ ha₁⟩ hit
  by_cases hz₂ : z ≤ 2
  · have hr : z - 1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith [lt_of_le_of_ne hz₂ ha₂]⟩
    have H := (h₂ (j,1)).2
    rw [show P (j,1) x = γ (τ 1) by simp only [P,γ,τ,Nat.cast_one]] at H
    have h := crossing_leg F.second hγ (θ := fun r => τ (1+r)) (by fun_prop)
      H hd' htr.second hr
    rw [add_sub_cancel] at h
    exact h hit
  have hr : z - 2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith [lt_of_le_of_ne hz.2 ha₃]⟩
  have H := (h₁ (j,2)).2
  rw [show P (j,2) x = γ (τ 2) by simp only [P,γ,τ,Nat.cast_ofNat]] at H
  have h := crossing_leg F.first hγ (θ := fun r => τ (2+r)) (by fun_prop)
    H hd' htr.third hr
  rw [add_sub_cancel] at h
  exact h hit

end LocalizedBoundary
