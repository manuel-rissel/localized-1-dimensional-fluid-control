module
public import SingleControl.IncomingPassage
public import Boundary.ControlledEvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The leading velocity in the nonlinear controlled segment -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {b ν σ δ r : ℝ} {F : ℝ → H Ω} {x : X Ω}
local notation "μ" => volume.restrict Ω

variable [pa : GatePair] {c : Chart Ω Γ} {w : HarmonicLifts c} {l : TraceLifts w}
  {D : Drift Ω} {z : ℝ → Scalar Ω} {G : ℝ → H Ω}


variable {m : Plane → ℝ} {Y : Extension.Flow (closure Ω) m}

variable {A U : Set Plane} {ρ g : Plane → ℝ}

theorem forward_exists (l : TraceLifts w) (hν : 0 < ν) (r σ : ℝ)
    (hδ : 0 < δ) (hb : δ ≤ b) (x : X Ω)
    (hf : MemLp F 2 (volume.restrict (Icc 0 b))) :
    ∃ s : Forward l ν r σ b δ F x, s.graphBound := by
  have h := signal_smooth r σ b δ
  obtain ⟨_,he⟩ := l.endpoints hν (mul_pos hδ zero_lt_one) (by rwa [mul_one]) x F hf
    0 (fun _ : Unit => signal r σ b δ) contDiff_const (fun _ => h)
    (h.continuous.comp continuous_snd)
    ((contDiff_infty_iff_deriv.mp h).2.continuous.comp continuous_snd)
  obtain ⟨s,hg,_⟩ := he ()
  exact ⟨s,hg⟩

theorem segment_precision (hy : Realizes l r Y) (hν : 0 < ν)
    (hA : A ⊆ frontier Ω) (hne : A.Nonempty) (ho : IsOpen U) (hu : frontier Ω ∩ U ⊆ A)
    (ha : closure (frontier Ω ∩ Function.support (lifted l r)) ⊆ U)
    (hρ : Injection.Depth Ω ρ)
    (hon : ∀ x ∈ frontier Ω, lifted l r x ≠ 0 → 0 < speed ρ Y.Z x)
    (hg : ContDiff ℝ ∞ g) (hl : ∀ x ∈ Ω, planarLap g x = 0)
    (hw : EqOn g (weight (speed ρ Y.Z) (lifted l r)) (frontier Ω))
    {d : ℝ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ ζ > 0, ∀ B : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ b ≥ δ, ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Icc 0 b)) →
      ∀ x : X Ω, (∃ s : Forward l ν r σ b δ F x, s.graphBound) ∧
        (‖curl Ω x‖^2 + Cut.tail ν b δ F ≤ B →
        ∀ s : Forward l ν r σ b δ F x, s.graphBound →
        ∃ (D : Drift Ω) (z : ℝ → Scalar Ω) (G : ℝ → H Ω) (e : ℝ → ℝ),
          Represents s D ∧ WeakDirichlet ν b 1 δ F D z G ∧ z 0 = curl Ω x ∧
          Passage w.mean.dom Y (lifted l r) σ (δ*ν) D (injected s z) e ∧
          ∀ t ∈ Icc (0:ℝ) 1, ∀ᵐ y ∂μ, d ≤ Metric.infDist y A →
            |total s t y - z t y| ≤ ζ ∧
            dist (curlVelocity w.mean.dom (injected s z t) y)
              ((-(σ^2 * moment t)) • turn (gradient g y)) ≤ σ^2*ε) := by
  have hsm : ContDiff ℝ ∞ (lifted l r) := contDiff_const.mul l.scalar.smooth
  obtain ⟨M,hM,hm⟩ := passage_limit Y w.mean.dom hA hne ho hu ha hρ hsm hon hg hl hw hd
  filter_upwards [self_mem_nhdsWithin,hm ε hε] with σ hσ hh
  have hp : 0 < σ := hσ
  intro ζ hζ B
  have ht : Tendsto (fun δ : ℝ => ν * (M*(δ*ν)/σ^3)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((h.mul_const ν).const_mul M).div_const (σ^3)).const_mul ν
  filter_upwards [self_mem_nhdsWithin,produces hy hν hp B,ht.eventually (gt_mem_nhds hζ)]
    with δ hδ hr hsmall
  intro b hb F hf x
  have hδ' : 0 < δ := hδ
  refine ⟨forward_exists l hν r σ hδ' hb x hf,?_⟩
  intro hB s hsg
  obtain ⟨D,z,G,e,hm',hz,h₀,hp'⟩ := hr s hsg (by simpa) hf hB
  refine ⟨D,z,G,e,hm',hz,h₀,hp',?_⟩
  intro t ht'
  filter_upwards [hh hp' t ht',Lp.coeFn_add ((σ/δ) • injected s z t) (z t),
    Lp.coeFn_smul (σ/δ) (injected s z t)] with y hx ha' hb'
  intro hdist
  refine ⟨?_,(hx hdist).2⟩
  rw [total_eq s hp hδ' z t,ha',Pi.add_apply,hb',Pi.smul_apply,smul_eq_mul,
    add_sub_cancel_right,abs_mul,abs_of_pos (by positivity : 0 < σ/δ)]
  rw [show σ/δ = ν * (σ/(δ*ν)) by field_simp,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hx hdist).1 hν.le).trans hsmall.le

theorem segment_limit (hy : Realizes l r Y) (hν : 0 < ν)
    (hA : A ⊆ frontier Ω) (hne : A.Nonempty) (ho : IsOpen U) (hu : frontier Ω ∩ U ⊆ A)
    (ha : closure (frontier Ω ∩ Function.support (lifted l r)) ⊆ U)
    (hρ : Injection.Depth Ω ρ)
    (hon : ∀ x ∈ frontier Ω, lifted l r x ≠ 0 → 0 < speed ρ Y.Z x)
    (hg : ContDiff ℝ ∞ g) (hl : ∀ x ∈ Ω, planarLap g x = 0)
    (hw : EqOn g (weight (speed ρ Y.Z) (lifted l r)) (frontier Ω))
    {d : ℝ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ B : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ b ≥ δ, ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Icc 0 b)) →
      ∀ x : X Ω, (∃ s : Forward l ν r σ b δ F x, s.graphBound) ∧
        (‖curl Ω x‖^2 + Cut.tail ν b δ F ≤ B →
        ∀ s : Forward l ν r σ b δ F x, s.graphBound →
        ∃ (D : Drift Ω) (z : ℝ → Scalar Ω) (G : ℝ → H Ω) (e : ℝ → ℝ),
          Represents s D ∧ WeakDirichlet ν b 1 δ F D z G ∧ z 0 = curl Ω x ∧
          Passage w.mean.dom Y (lifted l r) σ (δ*ν) D (injected s z) e ∧
          ∀ t ∈ Icc (0:ℝ) 1, ∀ᵐ y ∂μ, d ≤ Metric.infDist y A →
            |total s t y - z t y| ≤ ε ∧
            dist (curlVelocity w.mean.dom (injected s z t) y)
              ((-(σ^2 * moment t)) • turn (gradient g y)) ≤ σ^2*ε) := by
  filter_upwards [segment_precision hy hν hA hne ho hu ha hρ hon hg hl hw hd hε] with σ hs
  exact hs ε hε

end SingleControl.Reversal
