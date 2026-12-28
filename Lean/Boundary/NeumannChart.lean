module

public import Boundary.NeumannKernel

/-!
# Changes of half-plane coordinates

A signed flux of total mass zero gives a logarithmic potential well
defined up to a constant. The terms introduced by a change of pole
separate into a function of the boundary label and a function of the
evaluation point. The second integrates to zero.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary.HalfPlane
open Set MeasureTheory Spatial Filter
open scoped Topology

def upper := {z : Plane | 0 < z.2}

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {H : Plane → ℝ}
  {F G : Plane → Plane} {s t : ℝ → ℝ}

/-- A chart carrying a logarithmic representation, with an arbitrary
additive constant. Only interior values of the potential are prescribed. -/
structure Representation (c : Chart Ω Γ) (H : Plane → ℝ) (F : Plane → Plane)
    (s : ℝ → ℝ) : Prop where
  domain : BijOn F upper Ω
  smooth : ContDiff ℝ 1 F
  wall : ∀ y ∈ gates, F (s y,0) = c.ξ y
  labels : Measurable s
  integrable : ∀ a b : ℝ, 0 < b → Integrable (kernel s a b)
  potential : ∃ C : ℝ, ∀ a b : ℝ, 0 < b →
    Real.pi * H (F (a,b)) = C + ∫ y, kernel s a b y

theorem Representation.pull (h : Representation c H F s)
    (hG : BijOn G upper Ω) (hd : ContDiff ℝ 1 G) (hw : ∀ y ∈ gates, G (t y,0) = c.ξ y)
    (ht : Measurable t) (A : ℝ → ℝ) (hA : ∀ y ∈ gates, 0 < A y)
    (hi : Integrable (fun y => (flux y / 2) * Real.log (A y)))
    (htf : ∀ a b : ℝ, 0 < b → ∃ p q d : ℝ, 0 < q ∧ 0 < d ∧ F (p,q) = G (a,b) ∧
      ∀ y ∈ gates, ((s y - p)^2 + q^2)*d = ((t y - a)^2 + b^2)*A y) :
    Representation c H G t := by
  obtain ⟨C,hC⟩ := h.potential
  have claim (a b : ℝ) (hb : 0 < b) : Integrable (kernel t a b) ∧
      Real.pi * H (G (a,b)) = (C - ∫ y, (flux y / 2) * Real.log (A y)) +
        ∫ y, kernel t a b y := by
    obtain ⟨p,q,d,hq,hd,he,ht'⟩ := htf a b hb
    have eq : kernel t a b = fun y => (kernel s p q y + (flux y / 2) * Real.log (A y))
        - flux y * (Real.log d / 2) := by
      ext y
      by_cases hy : y ∈ gates
      · have hl := congrArg Real.log (ht' y hy)
        rw [Real.log_mul (by positivity) hd.ne',Real.log_mul (by positivity) (hA y hy).ne'] at hl
        unfold kernel
        linear_combination (flux y / 2) * hl
      simp [kernel,off_gates hy]
    have hf := h.integrable p q hq
    have hg := flux_integrable.mul_const (Real.log d / 2)
    rw [eq,← he,hC _ _ hq]
    refine ⟨(hf.add hi).sub hg,?_⟩
    have hj : Integrable (fun y => kernel s p q y + (flux y / 2) * Real.log (A y)) := hf.add hi
    rw [integral_sub hj hg,integral_add hf hi,integral_mul_const,zero_mass]
    ring
  exact ⟨hG,hd,hw,ht,fun a b hb => (claim a b hb).1,_,fun a b hb => (claim a b hb).2⟩

def affine (r m : ℝ) (z : Plane) : Plane := (m + z.1*r,z.2*r)

omit spatialPair in
lemma affine_bij {r : ℝ} (hr : 0 < r) (m : ℝ) : BijOn (affine r m) upper upper := by
  refine ⟨fun z hz => mul_pos hz hr,?_,?_⟩
  · intro z _ w _ h
    exact Prod.ext (mul_right_cancel₀ hr.ne' (add_left_cancel (congrArg Prod.fst h)))
      (mul_right_cancel₀ hr.ne' (congrArg Prod.snd h))
  intro z hz
  refine ⟨((z.1-m)/r,z.2/r), div_pos hz hr, ?_⟩
  simp [affine,div_mul_cancel₀ _ hr.ne']

theorem Representation.normalize (h : Representation c H F s) {r : ℝ} (hr : 0 < r) (m : ℝ) :
    Representation c H (F ∘ affine r m) (fun y => (s y-m)/r) := by
  have hs := h.labels
  refine h.pull (h.domain.comp (affine_bij hr m))
    (h.smooth.comp (by unfold affine; fun_prop)) ?_ (by fun_prop)
    (fun _ => r^2) (fun _ _ => by positivity)
    ((flux_integrable.div_const _).mul_const _) ?_
  · intro y hy
    simpa [affine,div_mul_cancel₀ _ hr.ne'] using h.wall y hy
  intro a b hb
  refine ⟨m+a*r,b*r,1,mul_pos hb hr,one_pos,rfl,?_⟩
  intro y _
  field_simp
  ring

def inversion (z : Plane) : Plane :=
  (z.1 / (z.1^2 + z.2^2), z.2 / (z.1^2 + z.2^2))

omit spatialPair in
lemma inversion_bij : BijOn inversion upper upper := by
  have pos (z : Plane) (hz : z ∈ upper) : 0 < z.1^2 + z.2^2 := by
    change 0 < z.2 at hz
    positivity
  have twice (z : Plane) (hz : z ∈ upper) : inversion (inversion z) = z := by
    have h := pos z hz
    have e : (inversion z).1^2 + (inversion z).2^2 = 1/(z.1^2 + z.2^2) := by
      simp only [inversion]
      field_simp
    unfold inversion at *
    rw [e]
    ext <;> dsimp <;> field_simp
  have hm : MapsTo inversion upper upper := fun z hz => div_pos hz (pos z hz)
  exact ⟨hm,fun z hz w hw he => by rw [← twice z hz,he,twice w hw],
    fun z hz => ⟨inversion z,hm hz,twice z hz⟩⟩

def invertAt (k : ℝ) (z : Plane) : Plane := affine 1 k (inversion z)

def reciprocal (s : ℝ → ℝ) (k y : ℝ) := 1 / (s y - k)

theorem Representation.invert (h : Representation c H F s) {k : ℝ} (hord : Ordered s k)
    (hd : ContDiff ℝ 1 G)
    (he : ∀ z : Plane, 0 ≤ z.2 → z ≠ 0 → G z = F (invertAt k z))
    (hi : Integrable (fun y => (flux y / 2) * Real.log ((s y-k)^2))) :
    Representation c H G (reciprocal s k) := by
  have hne (y : ℝ) (hy : y ∈ gates) : s y-k ≠ 0 := by
    rcases hy with h | h
    · exact (sub_neg.mpr (hord.1 y h)).ne
    · exact (sub_pos.mpr (hord.2 y h)).ne'
  have hg : BijOn G upper Ω := by
    apply (h.domain.comp ((affine_bij one_pos k).comp inversion_bij)).congr
    intro z hz
    change 0 < z.2 at hz
    exact (he z hz.le (fun e => hz.ne' (by simp [e]))).symm
  have hm := h.labels
  refine h.pull hg hd ?_ (by unfold reciprocal; fun_prop) (fun y => (s y-k)^2)
    (fun y hy => sq_pos_of_ne_zero (hne y hy)) hi ?_
  · intro y hy
    have hn := hne y hy
    have hn' : reciprocal s k y ≠ 0 := one_div_ne_zero hn
    rw [he _ le_rfl (fun e => hn' (congrArg Prod.fst e)),← h.wall y hy]
    congr 1
    ext <;> simp [invertAt,affine,inversion,reciprocal]
    field_simp
    ring
  intro a b hb
  have hp : 0 < a^2+b^2 := by positivity
  refine ⟨k + a/(a^2+b^2),b/(a^2+b^2),a^2+b^2,div_pos hb hp,hp,?_,?_⟩
  · rw [he _ hb.le (fun e => hb.ne' (congrArg Prod.snd e))]
    simp [invertAt,affine,inversion]
  intro y hy
  have hn := hne y hy
  unfold reciprocal
  field_simp
  ring

end LocalizedBoundary.HalfPlane
