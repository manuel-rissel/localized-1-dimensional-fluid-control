module
public import SingleControl.Theorems.FourierPhysical

/-! # The number of frequency pairs for a single periodic profile

Corollary 6.4 concerns independent coefficients. Here one scalar amplitude
multiplies the entire fixed field. The stated obstruction even holds when
the rest of its Fourier support need not be finite.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.SobolevObservations (forget)
open Planar.Periodic (V)
open Planar.Fourier (Freq)
open Planar.FourierControl (signedPair)
open scoped Topology ContDiff ComplexConjugate
attribute [local irreducible] TorusSobolev.HasOrder

/-- The conclusion of Theorem 2.3 for a given profile W, including
membership in the observation domain and the fixed mean constraint. -/
def ScalarControls (W : C(Torus, Registry.Plane)) : Prop :=
  ∀ ν T ε : ℝ, 0 < ν → 0 < T → 0 < ε → ∀ r k : ℕ, 1 ≤ k →
  ∀ f : ℝ → L2, MemL2Hs (max 1 r - 1) T f →
  (∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) →
  ∀ x : L2, Velocity x → ∀ v : V r,
  mean (forget r v.val) = mean x + (∫ t in (0:ℝ)..T, mean (f t)) →
  ∀ U ∈ 𝓝 v, ∀ G : V r → Fin k → ℝ, ContDiffOn ℝ 1 G U →
  (∀ y : Fin k → ℝ, ∃ w : V r, mean (forget r w.val) = 0 ∧ fderiv ℝ G v w = y) →
  ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo 0 T ∧
    ∃ u : ℝ → L2, Solution ν T x (fun t => f t + α t • toL2 W) u ∧
      ∃ y : V r, forget r y.val = u T ∧ y ∈ U ∧
        hsNorm r (u T - forget r v.val) < ε ∧ G y = G v

variable {W : C(Torus, Registry.Plane)} {k l : Freq}

theorem scalar_controls_iff : ScalarControls W ↔ FamilyControls (fun _ : Unit => W) := by
  constructor
  · intro h ν T ε hν hT hε r n hn f hf hr x hx v hv U hU G hG hD
    obtain ⟨α,hα,hc,hs,u,hu,hy⟩ := h ν T ε hν hT hε r n hn f hf hr x hx v hv U hU G hG hD
    refine ⟨fun _ => α,fun _ => ⟨hα,hc,hs⟩,u,?_,hy⟩
    have he : Planar.FiniteControls.total f (fun _ : Unit => W) (fun _ => α) =
        (fun t => f t + α t • toL2 W) := by funext t; simp [Planar.FiniteControls.total]
    rwa [he]
  · intro h ν T ε hν hT hε r n hn f hf hr x hx v hv U hU G hG hD
    obtain ⟨c,hc,u,hu,hy⟩ := h ν T ε hν hT hε r n hn f hf hr x hx v hv U hU G hG hD
    obtain ⟨ha,hk,hs⟩ := hc ()
    refine ⟨c (),ha,hk,hs,u,?_,hy⟩
    have he : Planar.FiniteControls.total f (fun _ : Unit => W) c =
        (fun t => f t + c () t • toL2 W) := by funext t; simp [Planar.FiniteControls.total]
    rwa [he] at hu

theorem no_single_two_pairs (hu : Velocity (toL2 W)) (hz : mean (toL2 W) = 0)
    (hs : ∀ j ∉ signedPair k l, coeff (toL2 W) j = 0) : ¬ ScalarControls W :=
  fun hc => HalfTurn.no_two_pairs_physical hu hz hs (scalar_controls_iff.mp hc)

theorem opposite_active {u : L2} (hr : IsReal u) (hk : coeff u k ≠ 0) :
    coeff u (-k) ≠ 0 := by
  intro he
  apply hk
  funext i
  have h := (TorusReal.isReal_iff_fourier _).mp
    ((PeriodL2.isReal_pullback_iff period_pos u).mpr hr) (SobolevNorm.frequency k) i
  have hn : SobolevNorm.frequency (-k) = -SobolevNorm.frequency k := by
    funext a
    fin_cases a <;> rfl
  have hp (j : Freq) : coeff u j i =
      TorusFourier.fourier (PeriodL2.pullback period_pos u) (SobolevNorm.frequency j) i := by
    refine (SobolevNorm.coefficient_eq u j i).symm.trans ?_
    exact congrArg (fun z : FourierLeray.Coefficient => z i)
      (PeriodL2.coefficient_pullback period_pos u (SobolevNorm.frequency j))
  rw [← hn,← hp,← hp,he] at h
  exact h.symm.trans (map_zero _)

/-- At least three distinct pairs ±k, ±l, ±m must occur in the actual
Fourier spectrum. No sufficiency claim is made for three pairs. -/
theorem three_frequency_pairs (hu : Velocity (toL2 W)) (hz : mean (toL2 W) = 0)
    (hc : ScalarControls W) :
    ∃ k l m : Freq, k ≠ 0 ∧ l ≠ 0 ∧ m ≠ 0 ∧
      l ≠ k ∧ l ≠ -k ∧ m ≠ k ∧ m ≠ -k ∧ m ≠ l ∧ m ≠ -l ∧
      coeff (toL2 W) k ≠ 0 ∧ coeff (toL2 W) (-k) ≠ 0 ∧
      coeff (toL2 W) l ≠ 0 ∧ coeff (toL2 W) (-l) ≠ 0 ∧
      coeff (toL2 W) m ≠ 0 ∧ coeff (toL2 W) (-m) ≠ 0 := by
  obtain ⟨k,l,m,hk,hl,hm,h₁,h₂,h₃,h₄,h₅,h₆,ck,cl,cm⟩ :=
    HalfTurn.three_frequency_pairs hu hz (scalar_controls_iff.mp hc)
  exact ⟨k,l,m,hk,hl,hm,h₁,h₂,h₃,h₄,h₅,h₆,ck,opposite_active hu.1 ck,
    cl,opposite_active hu.1 cl,cm,opposite_active hu.1 cm⟩

end SingleControl.Theorems
