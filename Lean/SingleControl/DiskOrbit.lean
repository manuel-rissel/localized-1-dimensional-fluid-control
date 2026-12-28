module
public import Planar.TwoDisk.Geometry

/-!
# A neighbourhood of pure translations

Fix two admissible centres with nonzero difference w. Opposite rotations
produce the displacement (1-β)w for a unit complex β near 1. Two such
displacements with conjugate multipliers have a sum parallel to w and a
difference perpendicular to w. The formulas below give every small complex
displacement explicitly. This replaces the inverse function theorem in
the open-orbit argument.
-/
@[expose] public noncomputable section
namespace SingleControl.Disk
open Set Metric Filter Planar.Interior.TwoDisk
open scoped Topology ComplexConjugate
set_option maxHeartbeats 800000
variable {m n y d q w : ℂ} {b R L ρ : ℝ}

/-- Strict inequalities ensure that each centre remains usable throughout
a sufficiently small move of the seed. -/
def Room (R ρ : ℝ) (y d : ℂ) : Prop := ρ < ‖y-d‖ ∧ ‖y-d‖ < R-ρ

theorem Room.open_set (R ρ : ℝ) (d : ℂ) : IsOpen {y | Room R ρ y d} :=
  isOpen_Ioo.preimage (continuous_id.sub continuous_const).norm

theorem two_centres (g : Geometry m n b R L) (hρ : 0 < ρ) (hR : 4*ρ ≤ R)
    (hy : ‖y-n‖ < 3*ρ) :
    ∃ d ∈ allowed m n b, ∃ q ∈ allowed m n b, d ≠ q ∧ Room R ρ y d ∧ Room R ρ y q := by
  obtain ⟨_,α,hα,hα'⟩ := equal_radii g.positive g.orbit g.separation
  let γ := fun t => arc α t * m
  have hc : Continuous γ := (arc_continuous α).mul continuous_const
  have h₀ : γ 0 = n := by rw [show γ 0 = arc α 0 * m from rfl,arc_zero hα,hα']
  have h₁ : γ 1 = -m := by simp only [γ,arc_one,neg_one_mul]
  have far : 3*ρ < ‖y-γ 1‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub n y (-m)
    rw [norm_sub_rev n y,sub_neg_eq_add] at h
    rw [h₁]
    linarith [g.opposite,g.bound]
  let u := max ρ ‖y-n‖
  have hu : u < 3*ρ := max_lt (by linarith) hy
  have hit (s : ℝ) (hs : s ∈ Ioo u (3*ρ)) :
      ∃ d ∈ allowed m n b, ‖y-d‖ = s ∧ Room R ρ y d := by
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
      (continuous_const.sub hc).norm.continuousOn
      (show s ∈ Icc ‖y-γ 0‖ ‖y-γ 1‖ from
        ⟨by rw [h₀]; exact (le_max_right _ _).trans hs.1.le,(hs.2.trans far).le⟩)
    refine ⟨γ t,arc_allowed hα hα' g.separation g.opposite ht,he,?_⟩
    change ‖y-γ t‖ = s at he
    unfold Room
    rw [he]
    exact ⟨(le_max_left _ _).trans_lt hs.1,by linarith [hs.2]⟩
  obtain ⟨s,h₁',h₂'⟩ := exists_between hu
  obtain ⟨t,h₃,h₄⟩ := exists_between h₂'
  obtain ⟨d,hd,hd',hd''⟩ := hit s ⟨h₁',h₂'⟩
  obtain ⟨q,hq,hq',hq''⟩ := hit t ⟨h₁'.trans h₃,h₄⟩
  exact ⟨d,hd,q,hq,fun h => h₃.ne (by rw [← hd',← hq',h]),hd'',hq''⟩

/-- A family of small admissible displacements. Allowing the starting
point to vary is useful when concatenating moves. -/
structure Shift (P : ℂ → Prop) (y w : ℂ) (f : ℂ → ℂ) : Prop where
  cont : ContinuousAt f 0
  zero : f 0 = 0
  move : ∀ x : ℂ → ℂ, ContinuousAt x 0 → x 0 = y →
    ∀ᶠ t in 𝓝 (0:ℂ), P (x t) ↔ P (x t + f t * w)

variable {P : ℂ → Prop} {f g : ℂ → ℂ}

theorem Shift.add (hf : Shift P y w f) (hg : Shift P y w g) :
    Shift P y w (fun t => f t + g t) := by
  refine ⟨hf.cont.add hg.cont,by simp [hf.zero,hg.zero],?_⟩
  intro x hx he
  filter_upwards [hf.move x hx he,
    hg.move (fun t => x t + f t * w) (hx.add (hf.cont.mul continuousAt_const))
      (by simp [hf.zero,he])] with t h₁ h₂
  rw [add_mul,← add_assoc]
  exact h₁.trans h₂

theorem Shift.neg (hf : Shift P y w f) :
    Shift P y w (fun t => -f t) := by
  refine ⟨hf.cont.neg,by simp [hf.zero],?_⟩
  intro x hx he
  filter_upwards [hf.move (fun t => x t + -f t * w) (hx.add (hf.cont.neg.mul continuousAt_const))
    (by simp [hf.zero,he])] with t h
  rw [show x t + -f t * w + f t * w = x t by ring] at h
  exact h.symm

def phaseRe (r : ℝ) : ℂ := ⟨1-r/2,Real.sqrt (1-(1-r/2)^2)⟩
def phaseIm (r : ℝ) : ℂ := ⟨Real.sqrt (1-(r/2)^2),r/2⟩

theorem phaseRe_cont : Continuous phaseRe := by
  change Continuous (fun r : ℝ => Complex.equivRealProdCLM.symm (1-r/2,Real.sqrt (1-(1-r/2)^2)))
  fun_prop

theorem phaseIm_cont : Continuous phaseIm := by
  change Continuous (fun r : ℝ => Complex.equivRealProdCLM.symm (Real.sqrt (1-(r/2)^2),r/2))
  fun_prop

theorem phaseRe_unit (r : ℝ) (h : 0 ≤ r) (h' : r ≤ 1) : ‖phaseRe r‖ = 1 := by
  have he : 0 ≤ 1-(1-r/2)^2 := by nlinarith
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm,Complex.normSq_apply]
  simp only [phaseRe,Real.mul_self_sqrt he]
  ring

theorem phaseIm_unit (r : ℝ) (h : -1 ≤ r) (h' : r ≤ 1) : ‖phaseIm r‖ = 1 := by
  have he : 0 ≤ 1-(r/2)^2 := by nlinarith
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm,Complex.normSq_apply]
  simp only [phaseIm,Real.mul_self_sqrt he]
  ring

/-- Two opposite turns permit each small unit phase. -/
def Allows (P : ℂ → Prop) (y w : ℂ) : Prop :=
  ∀ β : ℂ → ℂ, ContinuousAt β 0 → β 0 = 1 →
    (∀ᶠ t in 𝓝 (0:ℂ), ‖β t‖ = 1) → Shift P y w (fun t => 1-β t)

theorem Allows.real (h : Allows P y w) (r : ℂ → ℝ) (hc : ContinuousAt r 0)
    (hr : r 0 = 0) (hp : ∀ t, 0 ≤ r t) : Shift P y w (fun t => r t) := by
  let β := fun t => phaseRe (r t)
  have hβ : ContinuousAt β 0 := phaseRe_cont.continuousAt.comp hc
  have he : β 0 = 1 := by apply Complex.ext <;> norm_num [β,hr,phaseRe]
  have hu : ∀ᶠ t in 𝓝 (0:ℂ), ‖β t‖ = 1 := by
    filter_upwards [hc.eventually (gt_mem_nhds (show r 0 < 1 by simp [hr]))] with t ht
    exact phaseRe_unit (r t) (hp t) (le_of_lt ht)
  have h₁ := h β hβ he hu
  have h₂ := h (fun t => conj (β t)) (Complex.continuous_conj.continuousAt.comp hβ)
    (by simp [he]) (by simpa using hu)
  convert h₁.add h₂ using 1
  funext t
  apply Complex.ext <;> simp [β,phaseRe]

theorem Allows.imag (h : Allows P y w) : Shift P y w (fun t => t.im * Complex.I) := by
  let β := fun t : ℂ => phaseIm t.im
  have hc : ContinuousAt Complex.im 0 := Complex.continuous_im.continuousAt
  have hβ : ContinuousAt β 0 := phaseIm_cont.continuousAt.comp hc
  have he : β 0 = 1 := by apply Complex.ext <;> norm_num [β,phaseIm]
  have hu : ∀ᶠ t in 𝓝 (0:ℂ), ‖β t‖ = 1 := by
    filter_upwards [hc.eventually (Ioo_mem_nhds (show -1 < (0:ℂ).im by simp)
      (show (0:ℂ).im < 1 by simp))] with t ht
    exact phaseIm_unit t.im ht.1.le ht.2.le
  have h₁ := h β hβ he hu
  have h₂ := h (fun t => conj (β t)) (Complex.continuous_conj.continuousAt.comp hβ)
    (by simp [he]) (by simpa using hu)
  convert h₂.add h₁.neg using 1
  funext t
  apply Complex.ext <;> simp [β,phaseIm]

theorem Allows.id (h : Allows P y w) : Shift P y w (fun t => t) := by
  have h₁ := h.real (fun t => max t.re 0) (by fun_prop) (by simp) (fun _ => le_max_right _ _)
  have h₂ := h.real (fun t => max (-t.re) 0) (by fun_prop) (by simp) (fun _ => le_max_right _ _)
  convert (h₁.add h₂.neg).add h.imag using 1
  funext t
  apply Complex.ext
  · rcases le_total 0 t.re with ht|ht
    · simp [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht)]
    · simp [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht)]
  · simp

theorem Allows.locally (h : Allows P y w) (hw : w ≠ 0) :
    ∀ᶠ z in 𝓝 y, P y ↔ P z := by
  have ht : Tendsto (fun z => (z-y)/w) (𝓝 y) (𝓝 0) := by
    simpa using (show Continuous (fun z => (z-y)/w) by fun_prop).continuousAt
      (x := y) |>.tendsto
  filter_upwards [ht.eventually (h.id.move (fun _ => y) continuousAt_const rfl)] with z hz
  simpa [div_mul_cancel₀ _ hw] using hz

end SingleControl.Disk
