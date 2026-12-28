module
public import SingleControl.TorusEvolutionDelay
public import SingleControl.TorusEvolutionLaplacian

/-! # Free and controlled evolution on the torus

Here T is the duration of a fixed observation interval with time measured
from its starting point, and f denotes the full force. At varying starting
times, joint_evolution and smoothing instead use absolute time on [0,T]
and translate the full force by the initial time. -/

@[expose] public noncomputable section
namespace SingleControl.TorusEvolution
open Set MeasureTheory Filter FlowAnalysis ControlFoundations ControlFoundations.Registry
open Planar.Extras.TorusData
open scoped Topology
variable {ν T R : ℝ} {j m : ℕ}

open Planar.PeriodicData
open ControlFoundations.SobolevObservations (H forget)
attribute [local irreducible] TorusSobolev.HasOrder
variable {a b s t : ℝ}

variable {l L : ℝ} {μ : ℕ → ℝ} {x : L2} {f u : ℝ → L2}
variable {y : ℕ → L2} {g v : ℕ → ℝ → L2}

theorem varying_energy (hm : 1 ≤ m) (hj : j ≤ m) (hT : 0 < T) (hb : b ∈ Icc 0 T)
    (hs : 0 < b ∨ 0 = j) (hl : 0 < l) (hν : ν ∈ Icc l L)
    (hμ : ∀ n, μ n ∈ Icc l L) (hμν : Tendsto μ atTop (𝓝 ν))
    (hd : Data m T x f) (hu : Solution ν T x f u)
    (hD : ∀ n, Data m T (y n) (g n)) (hv : ∀ n, Solution (μ n) T (y n) (g n) (v n))
    (hy : Tendsto y atTop (𝓝 x))
    (hgf : Tendsto (fun n => ∫ t in Icc 0 T,
      hsNorm (m-1) (g n t - f t)^2) atTop (𝓝 0)) :
    Stable j b T v u := by
  refine varying_stability hm hj hT hb hs hl hν hμ hμν (SobolevNorm.memHs_zero x)
    hd hu hD hv (fun n => SobolevNorm.memHs_zero (y n)) ?_ hgf
  simpa only [SobolevNorm.hsNorm_zero,ordinaryL2Norm,mul_zero] using
    (tendsto_iff_norm_sub_tendsto_zero.mp hy).const_mul period

/-- Lemmas on free evolution (ii) and controlled evolution, torus part.
The initial state can be any real solenoidal L² velocity and the real
total force can have arbitrary mean and divergence. The viscosity,
velocity and total force may vary simultaneously. Both trajectory norms
are controlled at every order 0 ≤ j ≤ m. -/
theorem controlled_evolution (hm : 1 ≤ m) (hT : 0 < T) (hl : 0 < l)
    (hν : ν ∈ Icc l L) (hd : Data m T x f) :
    (∃ u, Solution ν T x f u) ∧
    ∀ u, Solution ν T x f u →
      (∀ w, Solution ν T x f w → EqOn u w (Icc 0 T)) ∧
      (∀ j : ℕ, j ≤ m → ∀ b ∈ Icc (0:ℝ) T,
        (0 < b ∨ MemHs j x) → StrongOn j b T u) ∧
      ∀ (μ : ℕ → ℝ) (y : ℕ → L2) (g v : ℕ → ℝ → L2),
        (∀ n, μ n ∈ Icc l L) → Tendsto μ atTop (𝓝 ν) →
        (∀ n, Data m T (y n) (g n)) →
        (∀ n, Solution (μ n) T (y n) (g n) (v n)) →
        Tendsto y atTop (𝓝 x) →
        Tendsto (fun n => ∫ t in Icc 0 T, hsNorm (m-1) (g n t - f t)^2) atTop (𝓝 0) →
        Stable 0 0 T v u ∧
        ∀ j : ℕ, j ≤ m → ∀ b ∈ Icc (0:ℝ) T,
          (0 < b ∨ (MemHs j x ∧ (∀ n, MemHs j (y n)) ∧
            Tendsto (fun n => hsNorm j (y n - x)) atTop (𝓝 0))) → Stable j b T v u := by
  have hν' := hl.trans_le hν.1
  have h := lemma_A_1_ii_and_A_2 hm hν' hT hd
  refine ⟨h.1,fun u hu => ⟨(h.2 u hu).1,fun _ hj _ hb => strong_solution hj hν' hT hb hd hu,?_⟩⟩
  intro μ y g v hμ hμν hD hv hy hg
  refine ⟨varying_energy hm (Nat.zero_le _) hT ⟨le_rfl,hT.le⟩ (.inr rfl)
    hl hν hμ hμν hd hu hD hv hy hg,?_⟩
  intro j hj b hb hs
  rcases hs with hp|⟨hx,hy',hyx⟩
  · exact varying_energy hm hj hT hb (.inl hp) hl hν hμ hμν hd hu hD hv hy hg
  exact varying_stability hm hj hT hb (.inr rfl) hl hν hμ hμν hx hd hu hD hv hy' hyx hg

end SingleControl.TorusEvolution
