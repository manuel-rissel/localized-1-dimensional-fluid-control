module
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Topology.TietzeExtension
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! # Bernstein approximation for the scalar pulse cone -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000



/-- A norm-closed cone containing zero. -/
structure ClosedCone (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  carrier : Set X
  zero : 0 ∈ carrier
  add : ∀ {x y}, x ∈ carrier → y ∈ carrier → x+y ∈ carrier
  scale : ∀ {c : ℝ} {x}, 0 ≤ c → x ∈ carrier → c • x ∈ carrier
  closed : IsClosed carrier

namespace ClosedCone

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Intersection of all closed positive cones containing the generators. -/
def generated (S : Set X) : ClosedCone X where
  carrier := {x | ∀ C : ClosedCone X, S ⊆ C.carrier → x ∈ C.carrier}
  zero := fun C _ => C.zero
  add := fun hx hy C h => C.add (hx C h) (hy C h)
  scale := fun hc hx C h => C.scale hc (hx C h)
  closed := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun C => isClosed_iInter fun _ => C.closed

def preimage (C : ClosedCone Y) (L : X →L[ℝ] Y) : ClosedCone X where
  carrier := L ⁻¹' C.carrier
  zero := by rw [mem_preimage,map_zero]; exact C.zero
  add := by
    intro x y hx hy
    rw [mem_preimage,map_add]
    exact C.add hx hy
  scale := by
    intro c x hc hx
    rw [mem_preimage,map_smul]
    exact C.scale hc hx
  closed := C.closed.preimage L.continuous

theorem sum {ι : Type*} (C : ClosedCone X) {s : Finset ι} {f : ι → X}
    (h : ∀ i, f i ∈ C.carrier) : ∑ i ∈ s, f i ∈ C.carrier := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact C.zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact C.add (h i) ih

end ClosedCone

abbrev Space (μ : Measure ℝ) := Lp ℝ 2 μ
variable {μ : Measure ℝ} {C : ClosedCone (Space μ)}

/-- A measurable function represents a member of the cone. -/
def Contains (C : ClosedCone (Space μ)) (f : ℝ → ℝ) : Prop :=
  ∃ u ∈ C.carrier, ⇑u =ᵐ[μ] f

theorem Contains.congr {f g : ℝ → ℝ} (hf : Contains C f) (h : f =ᵐ[μ] g) :
    Contains C g := by
  obtain ⟨u,hu,he⟩ := hf
  exact ⟨u,hu,he.trans h⟩

theorem Contains.add {f g : ℝ → ℝ} (hf : Contains C f) (hg : Contains C g) :
    Contains C (fun r => f r + g r) := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,he'⟩ := hg
  refine ⟨u+v,C.add hu hv,?_⟩
  filter_upwards [Lp.coeFn_add u v,he,he'] with r hr h h'
  simp only [hr,Pi.add_apply,h,h']

theorem Contains.mem {u : Space μ} (h : Contains C u) : u ∈ C.carrier := by
  obtain ⟨v,hv,he⟩ := h
  rwa [← Lp.ext he]

theorem Contains.scale {f : ℝ → ℝ} (hf : Contains C f) {a : ℝ} (ha : 0 ≤ a) :
    Contains C (fun r => a * f r) := by
  obtain ⟨u,hu,he⟩ := hf
  refine ⟨a • u,C.scale ha hu,?_⟩
  filter_upwards [Lp.coeFn_smul a u,he] with r hr h
  simp only [hr,Pi.smul_apply,smul_eq_mul,h]

theorem Contains.sum {ι : Type} [Fintype ι] (f : ι → ℝ → ℝ) (h : ∀ i, Contains C (f i)) :
    Contains C (fun r => ∑ i, f i r) := by
  choose u hu he using h
  refine ⟨∑ i, u i,C.sum hu,?_⟩
  filter_upwards [Lp.coeFn_finsetSum Finset.univ u,ae_all_iff.mpr he] with r hr h
  simp only [hr,Finset.sum_apply,h]

/-- Uniform approximation on a finite-measure set is sufficient for
the norm closure step. -/
theorem Contains.uniform [IsFiniteMeasure μ] {f : ℝ → ℝ} (hf : MemLp f 2 μ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ g : ℝ → ℝ, Contains C g ∧ ∀ᵐ r ∂μ, |f r - g r| ≤ δ) :
    Contains C f := by
  let e := (memLp_const (μ := μ) (p := 2) (1:ℝ)).toLp _
  refine ⟨hf.toLp f,C.closed.closure_subset ?_,hf.coeFn_toLp⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ := ε/(‖e‖+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨g,⟨u,hu,he⟩,hclose⟩ := h δ hδ
  refine ⟨u,hu,?_⟩
  rw [dist_eq_norm]
  have hb : ‖hf.toLp f - u‖ ≤ ‖δ • e‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (hf.toLp f) u,hf.coeFn_toLp,he,Lp.coeFn_smul δ e,
      (memLp_const (μ := μ) (p := 2) (1:ℝ)).coeFn_toLp,hclose] with r h₁ h₂ h₃ h₄ h₅ h₆
    change e r = 1 at h₅
    simp only [h₁,Pi.sub_apply,h₂,h₃,h₄,Pi.smul_apply,smul_eq_mul,h₅,mul_one,
      Real.norm_eq_abs,abs_of_pos hδ]
    exact h₆
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ] at hb
  have he : δ * (‖e‖+1) = ε := div_mul_cancel₀ _ (by positivity)
  exact hb.trans_lt (by linarith)


/-- Gaussian cut monomials on the two half lines. The chart Φ is
typically the normal distribution function. Only continuity and strict
monotonicity on the relevant segment will be used. -/
def Monomials (C : ClosedCone (Space μ)) (Φ : ℝ → I) : Prop :=
  ∀ s : ℝ, |s| = 1 → ∀ n k : ℕ, k ≤ n →
    Contains C (fun r => -s * max (s*r) 0 * (Φ (s*r) : ℝ)^k *
      (1 - (Φ (s*r) : ℝ))^(n-k))

variable {Φ : ℝ → I} {R s : ℝ}

/-- Nonnegative binomial coefficients and nonnegative samples suffice
for membership. -/
theorem Monomials.bernstein (h : Monomials C Φ) (hs : |s| = 1)
    (G : C(I,ℝ)) (hG : ∀ x, 0 ≤ G x) (n : ℕ) :
    Contains C (fun r => -s * max (s*r) 0 * bernsteinApproximation n G (Φ (s*r))) := by
  have hm (k : Fin (n+1)) := (h s hs n k k.is_le).scale
    (mul_nonneg (Nat.cast_nonneg (n.choose k) : 0 ≤ (n.choose k : ℝ)) (hG (bernstein.z k)))
  refine (Contains.sum _ hm).congr (Eventually.of_forall fun r => ?_)
  simp only [bernsteinApproximation.apply,Finset.mul_sum,bernstein_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Factor a continuous nonnegative multiplier through the Gaussian
chart and extend it without changing its sign. -/
theorem extension (hΦ : Continuous Φ) (hi : StrictMono Φ)
    (G : ℝ → ℝ) (hc : Continuous G) (hg : ∀ x, 0 ≤ G x) (R : ℝ) :
    ∃ g : C(I,ℝ), (∀ y, 0 ≤ g y) ∧ ∀ x ∈ Icc 0 R, g (Φ x) = G x := by
  let p : Icc (0:ℝ) R → I := fun r => Φ r
  have hp : Topology.IsClosedEmbedding p :=
    (hΦ.comp continuous_subtype_val).isClosedEmbedding fun _ _ h => Subtype.ext (hi.injective h)
  let f : C(Icc (0:ℝ) R,ℝ) := ⟨fun r => G r,hc.comp continuous_subtype_val⟩
  obtain ⟨g,hg',he⟩ := f.exists_extension_forall_mem_of_isClosedEmbedding
    (t := Ici (0:ℝ)) (fun r => hg r) ⟨0,le_rfl⟩ hp
  exact ⟨g,hg',fun x hx => congrFun he ⟨x,hx⟩⟩

theorem Monomials.multiplier [IsFiniteMeasure μ] (h : Monomials C Φ)
    (hΦ : Continuous Φ) (hi : StrictMono Φ)
    (hR : 0 ≤ R) (hb : ∀ᵐ r ∂μ, |r| ≤ R)
    (hs : |s| = 1) (G : ℝ → ℝ) (hc : Continuous G) (hg : ∀ x, 0 ≤ G x) :
    Contains C (fun r => -s * max (s*r) 0 * G (s*r)) := by
  obtain ⟨g,hg',he⟩ := extension hΦ hi G hc hg R
  have hb' : ∀ᵐ r ∂μ, |s*r| ≤ R := by
    filter_upwards [hb] with r hr
    rw [abs_mul,hs,one_mul]
    exact hr
  have hw (r : ℝ) (hr : |s*r| ≤ R) : |-s * max (s*r) 0| ≤ R := by
    rw [abs_mul,abs_neg,hs,one_mul,abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans hr) hR
  have hc' : Continuous (fun r => -s * max (s*r) 0 * g (Φ (s*r))) :=
    (continuous_const.mul ((continuous_const.mul continuous_id).max continuous_const)).mul
      (g.continuous.comp (hΦ.comp (continuous_const.mul continuous_id)))
  have hm : MemLp (fun r => -s * max (s*r) 0 * g (Φ (s*r))) 2 μ := by
    apply MemLp.of_bound hc'.aestronglyMeasurable (R * ‖g‖)
    filter_upwards [hb'] with r hr
    rw [norm_mul]
    exact mul_le_mul (hw r hr) (g.norm_coe_le_norm _) (norm_nonneg _) hR
  refine (Contains.uniform (C := C) hm ?_).congr ?_
  · intro δ hδ
    have hd : 0 < δ / (R+1) := by positivity
    obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (bernsteinApproximation_uniform g)
      _ hd).exists
    refine ⟨_,h.bernstein hs g hg' n,?_⟩
    filter_upwards [hb'] with r hr
    rw [← mul_sub,abs_mul]
    have h₁ : |g (Φ (s*r)) - bernsteinApproximation n g (Φ (s*r))| < δ/(R+1) := by
      rw [← Real.dist_eq,dist_comm]
      exact (ContinuousMap.dist_lt_iff hd).mp hn _
    have h₂ := mul_le_mul (hw r hr) h₁.le (abs_nonneg _) hR
    have h₃ : (R+1) * (δ/(R+1)) = δ := mul_div_cancel₀ _ (by positivity)
    exact h₂.trans (by linarith)
  · filter_upwards [hb'] with r hr
    by_cases ht : 0 ≤ s*r
    · rw [he _ ⟨ht,(le_abs_self _).trans hr⟩]
    · simp [max_eq_right (le_of_not_ge ht)]


/-- The two rays of Theorem A.8, after the monomials have been produced.
Division by r causes no issue because the test function vanishes on
a neighbourhood of zero. -/
theorem Monomials.ray [IsFiniteMeasure μ] (h : Monomials C Φ)
    (hΦ : Continuous Φ) (hi : StrictMono Φ) (hR : 0 ≤ R)
    (hb : ∀ᵐ r ∂μ, |r| ≤ R) (hs : |s| = 1)
    (F : ℝ → ℝ) (hc : Continuous F) (hf : ∀ x, 0 ≤ F x)
    (hsupp : tsupport F ⊆ Ioi 0) :
    Contains C (fun r => -s * F (s*r)) := by
  have hz (x : ℝ) (hx : x ≤ 0) : F x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hx.not_gt (hsupp h))
  let G : ℝ → ℝ := fun x => F x / x
  have hcont : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : x = 0
    · subst x
      apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
      have hn : (0 : ℝ) ∉ tsupport F := fun hh => lt_irrefl _ (hsupp hh)
      filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds hn] with y hy
      simp [G,image_eq_zero_of_notMem_tsupport (show y ∉ tsupport F from hy)]
    · exact hc.continuousAt.div continuousAt_id h
  have hnon (x : ℝ) : 0 ≤ G x := by
    rcases le_total x 0 with h|h
    · simp [G,hz x h]
    · exact div_nonneg (hf x) h
  apply (h.multiplier hΦ hi hR hb hs G hcont hnon).congr
  refine Eventually.of_forall fun r => ?_
  rcases le_or_gt (s*r) 0 with h|h
  · simp [max_eq_right h,hz _ h]
  · simp only [G,max_eq_left h.le,mul_assoc,mul_div_cancel₀ _ h.ne']

/-- Using both signs, every negative multiple of the coordinate by a
continuous nonnegative scalar function belongs to the scalar cone. -/
theorem Monomials.continuous [IsFiniteMeasure μ] (h : Monomials C Φ)
    (hΦ : Continuous Φ) (hi : StrictMono Φ)
    (hR : 0 ≤ R) (hb : ∀ᵐ r ∂μ, |r| ≤ R)
    (G : ℝ → ℝ) (hc : Continuous G) (hg : ∀ x, 0 ≤ G x) :
    Contains C (fun r => -r * G r) := by
  have hp := h.multiplier hΦ hi hR hb (s := 1) (by norm_num) G hc hg
  have hn := h.multiplier hΦ hi hR hb (s := -1) (by norm_num) (fun r => G (-r))
    (hc.comp continuous_neg) (fun x => hg _)
  refine (hp.add hn).congr (Eventually.of_forall fun r => ?_)
  simp only [one_mul,neg_mul,neg_neg]
  rcases le_total 0 r with h|h
  · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]

end SingleControl.Cone
