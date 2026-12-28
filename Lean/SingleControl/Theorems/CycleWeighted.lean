module
public import SingleControl.Theorems.CycleRoute

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Physical reversal schedules for the weighted profiles -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary.Common

section
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {A : Type} [TopologicalSpace A]
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

open SingleControl.SignedRealization
variable {I : Law p} {χ : Plane → ℝ} {q : ℝ → ℝ}

def Play (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (B : Extension.Flow (closure Ω) χ) :=
  ∀ {A : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A],
    ∀ S : A → ℝ, Continuous S → (∀ i, 0 < S i) →
      ∀ D : Set (A × Plane), IsCompact D →
        (∀ i, ∀ t ∈ Icc 0 (S i), ∀ x, (i,x) ∈ D → B.Φ (-t) x ∉ inlet c) →
          ∀ l v : A → Cut.Passage Ω, (∀ i, (v i).active = (l i).active) →
            (∀ i, EqOn (v i).back (B.Φ (-S i) ∘ (l i).back) (l i).active) →
            (∀ i, ∀ x ∈ (l i).active, (i,(l i).back x) ∈ D) →
            Route dom c Y φ l v

theorem train_weighted (hY : ProfileLift p Y)
    (hq : Signed.Positive p I.φ q ∨ JointWall.Available dom c Y I.φ q)
    (hψ : Inlet.Trace c (I.φ+q)) (hn : ∃ y, (I.φ+q) y ≠ 0) :
    ∃ g : Switched.Stream, Weighted p (I.φ+q) g ∧
      ∃ B : Extension.Flow (closure Ω) (-g.ψ),
      B.Z ∈ SingleControl.Chart.sources Ω (inlet c) ∧ Play dom c Y I.φ B := by
  obtain ⟨u,_,_⟩ := Cut.clearing_cut dom hY
  obtain ⟨D,hD⟩ := c.aligned_chart dom
  have h := domain_whole_wall dom
  have lifts (pa : GatePair) : ∃ m : @HarmonicLifts pa _ _ D,
      Nonempty (@TraceLifts pa _ _ D m) := by
    obtain ⟨m⟩ := h.harmonic_lifts h.dirichlet_solver hD.oriented hD.embedded
    exact ⟨m,m.trace_lifts h hD.oriented⟩
  obtain ⟨m₀,⟨j₀⟩⟩ := lifts p.gates
  have hcone : ConeRealization dom p Y I.φ := by
    intro T η ε
    exact Cone.Passive.realization dom hY I.trace I.nonzero
  obtain ⟨m,⟨j⟩⟩ := lifts (Wall.pair p hψ hn)
  obtain ⟨g,hg,B,hB,hpair⟩ := uniform_weighted hψ hn hD j dom hY u j₀ zero_lt_one
  refine ⟨g,hg,B,hB,?_⟩
  intro A _ _ _ S hs' hS C hC hp l r hw hb hs
  exact route hpair dom hB (isCompact_Icc.image c.smooth.continuous).isClosed
    (inlet_on_wall dom c) (inlet_nonempty c) C hC hs' hS hp hw hb hs
    (fun _ hW _ hσ hp => copy_push hψ hn j hY I.trace hD hq hcone hW hσ hp)
    (fun _ hW _ hσ hp => copy_pull j₀ hY I.trace hD hcone hW hσ hp)

end

section
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open SingleControl.Cone.Rough Planar.ArcControl
variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


variable {M : ℝ} {g : Extension.Flow K ψ}
    {B : Extension.Flow (closure Ω) χ}


variable {L : ℝ} {x : Plane}


open SingleControl.SignedRealization
variable {I : Law p} {q : ℝ → ℝ}

def Reach (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (Z : Plane → Plane) (t : ℝ) :=
  ∃ M : ℝ, ∀ r : ℝ, 0 < r → ∃ χ : Plane → ℝ, ∃ B : Extension.Flow (closure Ω) χ,
    B.Z ∈ SingleControl.Chart.sources Ω (inlet c) ∧ Play dom c Y φ B ∧
    ∀ x ∈ closure Ω, ‖(-r) • B.Z x - t • Z x‖ ≤ r*M

theorem train_approx (hY : ProfileLift p Y) (hq : Direction dom p Y I q)
    (hs : Weighted p q s) (ht : 0 ≤ t)
    (hz : EqOn g.Z (Extension.field s.ψ) (closure Ω)) :
    Reach dom c Y I.φ g.Z t := by
  have htr := hq.trace
  obtain ⟨f,hf⟩ := Signed.weighted_stream dom p I.trace
  obtain ⟨M,hm⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (Extension.field_smooth f.smooth).continuous.continuousOn
  obtain ⟨N,hN⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (Extension.field_smooth s.smooth).continuous.continuousOn
  refine ⟨M+N,?_⟩
  intro r hr
  obtain ⟨b,hb,hne,hpass⟩ := Playback.correction hq (div_nonneg ht hr.le)
  have htr' : Inlet.Trace c (I.φ+(t/r+b) • q) := by
    refine ⟨I.trace.smooth.add (htr.smooth.const_smul (t/r+b)),?_⟩
    intro y hy
    rw [Pi.add_apply,I.trace.off _ hy,Pi.smul_apply,htr.off _ hy,smul_zero,add_zero]
  obtain ⟨g,hg,B,hB,hplay⟩ := train_weighted hY hpass htr' hne
  refine ⟨_,B,hB,hplay,?_⟩
  intro x hx
  have he (y) (hy : y ∈ Ioo 0 c.L) :
      p.u y ^ 2 * ((t/r+b) • q) y = (t/r+b) * s.ψ (c.ξ y) := by
    rw [hs.2.1 y hy,Pi.smul_apply,smul_eq_mul]
    ring
  have h := GeneralTrace.harmonic_field dom hg hf hs.1 hs.2.2 he B x hx
  rw [neg_smul,← smul_neg,h,hz hx,add_smul,add_comm ((t/r) • _) (b • _),← add_assoc,
    smul_add,smul_smul,mul_div_cancel₀ _ hr.ne',add_sub_cancel_right,norm_smul_of_nonneg hr.le]
  apply mul_le_mul_of_nonneg_left _ hr.le
  refine (norm_add_le _ _).trans (add_le_add (hm _ hx) ?_)
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (hN _ hx)

end

end SingleControl.ClearanceBridge.Vary.Common
