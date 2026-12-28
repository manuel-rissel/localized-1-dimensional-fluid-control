module
public import SingleControl.LayerLaplacian
public import SingleControl.StreamError
import Mathlib.Tactic.Linarith

/-! # Identification of the velocity outside a layer -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology

variable {Ω Γ A : Set Plane} {a d g : Plane → ℝ} {H : ℝ → ℝ} {p σ q : ℝ}

def Confined (Ω A : Set Plane) (a d : Plane → ℝ) (σ q : ℝ) : Prop :=
  ∀ x ∈ Ω, q < infDist x A → x ∉ tsupport a ∨ σ < d x

theorem Confined.zero (hc : Confined Ω A a d σ q)
    (hd : ContDiff ℝ ∞ d) (hz : ∀ t ≤ 0, H t = 0) (hp : p ≤ 1)
    (hσ : 0 < σ) {x : Plane} (hx : x ∈ Ω) (hx' : q < infDist x A) :
    corrector a d H p σ =ᶠ[𝓝 x] 0 := by
  rcases hc _ hx hx' with h|h
  · filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds h] with y hy
    simp [corrector,image_eq_zero_of_notMem_tsupport (show y ∉ tsupport a from hy)]
  filter_upwards [hd.continuous.continuousAt.eventually (lt_mem_nhds h)] with y hy
  have ht : phase d p σ y ≤ 0 := by
    rw [phase,sub_nonpos,← div_eq_mul_inv,le_div_iff₀ hσ]
    exact (mul_le_of_le_one_left hσ.le hp).trans (le_of_lt hy)
  simp [corrector,hz _ ht]

theorem matching_far (hg : ContDiff ℝ ∞ g) {x : Plane}
    (he : corrector a d H p σ =ᶠ[𝓝 x] 0) :
    turn (gradient (matching a d g H p σ) x) =
      (-(σ^2 * H p)) • turn (gradient g x) := by
  have hf : matching a d g H p σ =ᶠ[𝓝 x] (-(σ^2*H p)) • g := by
    filter_upwards [he] with y hy
    simp [matching,hy]
  rw [← map_smul]
  congr 1
  unfold Spatial.gradient
  rw [hf.fderiv_eq,fderiv_const_smul (hg.differentiable (by simp) x),smul_add]
  simp only [smul_apply,smul_eq_mul,smul_smul]

local notation "μ" => volume.restrict Ω

theorem layer_estimate (dom : Domain Ω Γ) (hA : A ⊆ frontier Ω) (hne : A.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q B ε : ℝ, 0 < q → q < δ/8 → 0 ≤ B → 0 < ε →
      ∀ (a d g : Plane → ℝ) (H : ℝ → ℝ) (p σ : ℝ) (z : Scalar Ω),
      ContDiff ℝ ∞ a → ContDiff ℝ ∞ d → ContDiff ℝ ∞ g → ContDiff ℝ ∞ H →
      (∀ y ∈ frontier Ω, d y = 0) → EqOn g a (frontier Ω) →
      (∀ x ∈ Ω, planarLap g x = 0) → (∀ t ≤ 0, H t = 0) → p ≤ 1 → 0 < σ →
      Confined Ω A a d σ q →
      (∀ᵐ x ∂μ, |z x - planarLap (corrector a d H p σ) x| ≤ B) →
      (∀ᵐ x ∂μ, q < infDist x A → |z x| ≤ ε) →
      ∀ᵐ x ∂μ, δ ≤ infDist x A →
        dist (curlVelocity dom z x) ((-(σ^2 * H p)) • turn (gradient g x)) ≤
          C * (B*q^2+ε) := by
  obtain ⟨C,hC,hc⟩ := stream_error dom hA hne hδ
  refine ⟨C,hC,?_⟩
  intro q B ε hq hq' hB hε a d g H p σ z ha hd hg hH hw he hl hz hp hσ hcon hb ht
  have hs : ContDiff ℝ ∞ (matching a d g H p σ) :=
    (corrector_smooth ha hd hH p σ).sub (hg.const_smul (σ^2 * H p))
  have hin : ∀ᵐ x ∂μ, x ∈ Ω := ae_restrict_mem dom.isOpen.measurableSet
  have hh := hc q B ε hq hq' hB hε z _ hs (matching_wall hw he H p σ)
    (by
      filter_upwards [hb,hin] with x hx hi
      rwa [matching_lap ha hd hH hg hl p σ hi])
    (by
      filter_upwards [ht,hin] with x hx hi
      intro hdist
      have hzero := (hcon.zero hd hz hp hσ hi hdist).fderiv (𝕜 := ℝ)
      rw [matching_lap ha hd hH hg hl p σ hi,planarLap,hzero.fderiv_eq]
      simpa using hx hdist)
  filter_upwards [hh,hin] with x hx hi
  intro hdist
  have hzero := hcon.zero hd hz hp hσ hi (by linarith)
  rw [← matching_far hg hzero]
  exact hx hdist

end SingleControl.Reversal
