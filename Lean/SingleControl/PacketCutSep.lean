module
public import SingleControl.WavePacketCalculus
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Small positive coefficients for separating all tied weights -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open Filter Set
open scoped Topology

variable {J P : Type} (w : J → ℝ → ℝ) (BX : J → ℝ → ℝ × ℝ)
  (BV : P → J → ℝ → ℝ × ℝ)

/-- Complete coincidence at a level, testing every component, including the weight. -/
def Tied (i j : J) (t : ℝ) : Prop :=
  w i t = w j t ∧ BX i t = BX j t ∧ ∀ p, BV p i t = BV p j t

variable [Fintype P]

/-- Normalized displacement before the second lift. -/
def drift (a : ℝ) (b : P → ℝ) (j : J) (t : ℝ) : ℝ × ℝ :=
  a • BX j t + ∑ p, b p • BV p j t

variable {w BX BV} {i j : J} {a d t₀ A : ℝ} {b : P → ℝ}

theorem Tied.drift_eq (h : Tied w BX BV i j t₀) (a : ℝ) (b : P → ℝ) :
    drift BX BV a b i t₀ = drift BX BV a b j t₀ := by
  simp only [drift, h.2.1, h.2.2]

theorem drift_continuousAt (hX : ContinuousAt (BX j) t₀)
    (hV : ∀ p, ContinuousAt (BV p j) t₀) :
    ContinuousAt (drift BX BV a b j) t₀ :=
  by
    have h : ContinuousAt (fun t => ∑ p, b p • BV p j t) t₀ := by
      apply tendsto_finsetSum
      intro p _
      exact (continuousAt_const (y := b p)).smul (hV p)
    exact ((continuousAt_const (y := a)).smul hX).add h

theorem drift_lt (ha : 0 ≤ a) (hb : ∀ p, 0 ≤ b p) (hd : 0 < d)
    (hx : a * ‖BX j t₀‖ < d / 8) (hv : (∑ p, b p * ‖BV p j t₀‖) < d / 128) :
    ‖drift BX BV a b j t₀‖ < d / 4 := by
  refine (norm_add_le _ _).trans_lt ((add_le_add le_rfl (norm_sum_le _ _)).trans_lt ?_)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg (hb _)]
  linarith

private theorem avoid_pair (ha : 0 < a) (hne : ¬ Tied w BX BV i j t₀)
    (hw : w i t₀ = w j t₀) :
    Dense {b : P → ℝ | drift BX BV a b i t₀ ≠ drift BX BV a b j t₀} := by
  classical
  intro b
  by_cases h : drift BX BV a b i t₀ = drift BX BV a b j t₀
  · have hV : ∃ p, BV p i t₀ ≠ BV p j t₀ := by
      by_contra! he
      simp only [drift, he, add_left_inj] at h
      exact hne ⟨hw, smul_right_injective _ ha.ne' h, he⟩
    obtain ⟨p,hp⟩ := hV
    let f (s : ℝ) (q : P) := b q + if q = p then s else 0
    have hf : Continuous f := by
      apply continuous_pi
      intro q
      by_cases hq : q = p <;> simp [f,hq] <;> fun_prop
    have hf₀ : f 0 = b := by ext; simp [f]
    have he (s : ℝ) (k : J) :
        drift BX BV a (f s) k t₀ = drift BX BV a b k t₀ + s • BV p k t₀ := by
      simp only [drift,f,add_smul,Finset.sum_add_distrib,← add_assoc]
      simp [ite_smul]
    refine mem_closure_iff_nhds.mpr ?_
    intro S hS
    have hv : ∀ᶠ s in 𝓝[>] (0:ℝ), f s ∈ S :=
      (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (by rwa [hf₀])
    obtain ⟨s,hs,hs'⟩ := (hv.and (show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from
      self_mem_nhdsWithin)).exists
    refine ⟨f s,hs,?_⟩
    change drift BX BV a (f s) i t₀ ≠ drift BX BV a (f s) j t₀
    rw [he,he,h,ne_eq,add_right_inj]
    exact fun eq => hp (smul_right_injective _ hs'.ne' eq)
  · exact subset_closure (show b ∈ {b : P → ℝ | drift BX BV a b i t₀ ≠
      drift BX BV a b j t₀} from h)

variable [Fintype J]

/-- Even at prescribed positive first displacement, the coefficients resolving all
collisions are dense. No normal-component separation is used. -/
theorem dense_separation (w : J → ℝ → ℝ) (BX : J → ℝ → ℝ × ℝ)
    (BV : P → J → ℝ → ℝ × ℝ) (t₀ : ℝ) (ha : 0 < a) :
    Dense {b : P → ℝ | ∀ i j, w i t₀ = w j t₀ →
      (drift BX BV a b i t₀ = drift BX BV a b j t₀ ↔ Tied w BX BV i j t₀)} := by
  let S (ij : J × J) := {b : P → ℝ | w ij.1 t₀ = w ij.2 t₀ →
    ¬ Tied w BX BV ij.1 ij.2 t₀ →
    drift BX BV a b ij.1 t₀ ≠ drift BX BV a b ij.2 t₀}
  have hc (k : J) : Continuous (fun b => drift BX BV a b k t₀) :=
    continuous_const.add (continuous_finsetSum _ fun p _ =>
      (continuous_apply p).smul continuous_const)
  have hd : Dense (⋂ ij, S ij) := by
    apply dense_iInter_of_isOpen
    · rintro ⟨i,j⟩
      by_cases hw : w i t₀ = w j t₀
      · by_cases ht : Tied w BX BV i j t₀
        · simp [S,hw,ht]
        · simpa [S,hw,ht] using isOpen_ne_fun (hc i) (hc j)
      · simp [S,hw]
    · rintro ⟨i,j⟩
      by_cases hw : w i t₀ = w j t₀
      · by_cases ht : Tied w BX BV i j t₀
        · simp [S,hw,ht]
        · simpa [S,hw,ht] using avoid_pair ha ht hw
      · simp [S,hw]
  apply hd.mono
  intro b hb i j hw
  exact ⟨fun he => by_contra fun hn => mem_iInter.mp hb (i,j) hw hn he,
    fun ht => ht.drift_eq a b⟩

/-- Arbitrary bounds can be set for each probe after choosing the first coefficient.
The estimates count absolute displacements, so cancellation is unnecessary. -/
theorem separate (w : J → ℝ → ℝ) (hX : ∀ j, ContinuousAt (BX j) t₀)
    (hV : ∀ p j, ContinuousAt (BV p j) t₀) (hd : 0 < d) (hA : 0 < A)
    (B : ℝ → P → ℝ) (hB : ∀ a, 0 < a → a < A → ∀ p, 0 < B a p) :
    ∃ (a : ℝ) (b : P → ℝ), 0 < a ∧ a < A ∧ (∀ p, 0 < b p ∧ b p < B a p) ∧
      (∀ i j, w i t₀ = w j t₀ →
        (drift BX BV a b i t₀ = drift BX BV a b j t₀ ↔ Tied w BX BV i j t₀)) ∧
      ∀ᶠ t in 𝓝 t₀, ∀ j,
        a * ‖BX j t‖ < d / 8 ∧ (∑ p, b p * ‖BV p j t‖) < d / 128 := by
  have hp : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  have hax : ∀ᶠ a in 𝓝 (0:ℝ), ∀ j, a * ‖BX j t₀‖ < d / 8 :=
    eventually_all.mpr fun j =>
      (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const
        (by simp; positivity)
  obtain ⟨a,ha,haA,hax'⟩ := (hp.and (((eventually_lt_nhds hA).and hax).filter_mono
    nhdsWithin_le_nhds)).exists
  let V (b : P → ℝ) (j : J) := ∑ p, b p * ‖BV p j t₀‖
  have hvc (j : J) : Continuous (fun b => V b j) :=
    continuous_finsetSum _ fun p _ => (continuous_apply p).mul continuous_const
  have hbx : ∀ᶠ u in 𝓝 (0:ℝ), ∀ j, V (fun _ => u) j < d / 128 :=
    eventually_all.mpr fun j =>
      ((hvc j).comp (continuous_pi fun _ => continuous_id)).continuousAt.eventually_lt
        continuousAt_const (by simp [V]; positivity)
  have hbb : ∀ᶠ u in 𝓝 (0:ℝ), ∀ p, u < B a p :=
    eventually_all.mpr fun p => eventually_lt_nhds (hB a ha haA p)
  obtain ⟨u,hu,huB,hux⟩ := (hp.and ((hbb.and hbx).filter_mono nhdsWithin_le_nhds)).exists
  have hb₁ : ∀ᶠ b in 𝓝 (fun _ : P => u), ∀ p, 0 < b p ∧ b p < B a p :=
    eventually_all.mpr fun p =>
      (continuousAt_const.eventually_lt (continuous_apply p).continuousAt hu).and
        ((continuous_apply p).continuousAt.eventually_lt continuousAt_const (huB p))
  have hb₂ : ∀ᶠ b in 𝓝 (fun _ : P => u), ∀ j, V b j < d / 128 :=
    eventually_all.mpr fun j => (hvc j).continuousAt.eventually_lt continuousAt_const (hux j)
  obtain ⟨b,he,hb,hbv⟩ := (dense_separation w BX BV t₀ ha).inter_nhds_nonempty (hb₁.and hb₂)
  refine ⟨a,b,ha,haA,hb,he,eventually_all.mpr fun j => ?_⟩
  have hvt : ContinuousAt (fun t => ∑ p, b p * ‖BV p j t‖) t₀ := by
    apply tendsto_finsetSum
    intro p _
    exact continuousAt_const.mul (hV p j).norm
  exact ((continuousAt_const.mul (hX j).norm).eventually_lt continuousAt_const (hax' j)).and
    (hvt.eventually_lt continuousAt_const (hbv j))

end SingleControl.PacketCut
