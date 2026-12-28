module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.VectorEquiv
public import ControlFoundations.RadialCutoffs
public import FlowAnalysis.VortexTransport
public import FlowAnalysis.LinearizedReturn

/-!
# The interior profile (2.1) on a bounded domain

Coordinates on the plane use a product. Sizes of disks always use the
Euclidean sum of squares. The radial calculus adapts the argument of
ControlFoundations.RadialCutoffs directly to physical coordinates. No period,
torus embedding or periodic extension occurs in the definition of W.
-/

@[expose] public section
noncomputable section
namespace Planar.Profile
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis.Cutoff
open ControlFoundations.RadialCutoffs (χ χ_one χ_zero χ_smooth)
open scoped Topology

def sq (x : Plane) : ℝ := x.1^2 + x.2^2
def c (a : ℝ) : Plane := (a,0)
def p (a : ℝ) : Plane := (a/2, a * Real.sqrt 3 / 2)
def coreCut (b B q : ℝ) : ℝ := χ b B (Real.sqrt q)

theorem smooth_core {b B : ℝ} (hb : 0 < b) (hB : b < B) :
    ContDiff ℝ (⊤ : ℕ∞) (coreCut b B) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases h : q = 0
  · have hq : q < b^2 := h.symm ▸ sq_pos_of_pos hb
    apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hq] with y hy
    exact χ_one hB (Real.sqrt_le_iff.mpr ⟨hb.le,hy.le⟩)
  · exact (χ_smooth hB).contDiffAt.comp q (Real.contDiffAt_sqrt h)

/-- The radial coefficient takes the squared distance as argument. -/
def spin (g : ℝ → ℝ) (x : Plane) : Plane := (-g (sq x) * x.2, g (sq x) * x.1)
def atCentre (g : ℝ → ℝ) (z x : Plane) : Plane := spin g (x + -z)

theorem smooth_spin {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (spin g) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) sq := (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  exact ((hg.comp hs).neg.mul contDiff_snd).prodMk ((hg.comp hs).mul contDiff_fst)

theorem smooth_at {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (atCentre g z) :=
  (smooth_spin hg).comp (contDiff_id.add contDiff_const)

theorem div_at {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z x : Plane) :
    FlowAnalysis.PhysicalStress.divergence (atCentre g z) x = 0 := by
  unfold atCentre
  rw [FlowAnalysis.VortexTransport.divergence_translate,
    FlowAnalysis.VortexTransport.divergence_eq_slices
      ((smooth_spin hg).differentiable (by simp) (x + -z))]
  exact FlowAnalysis.Radial.radial_divergence_zero
    (hg.differentiable (by simp) ((x + -z).1 ^ 2 + (x + -z).2 ^ 2))

/-- The three fields have one common coefficient. -/
def raw (a : ℝ) (z x : Plane) : Plane :=
  atCentre (coreCut (2*a) (5*a/2)) z x +
    (atCentre (coreCut (a/20) (a/10)) (z+c a) x +
     atCentre (seedCoefficient (a/1000)) (z+p a) x)

def W (a : ℝ) (z : Plane) : Plane → Vec := vectorEquiv ∘ raw a z

variable {a : ℝ}

theorem raw_smooth (ha : 0 < a) (z : Plane) : ContDiff ℝ (⊤ : ℕ∞) (raw a z) :=
  (smooth_at (smooth_core (by linarith : 0 < 2*a) (by linarith : 2*a < 5*a/2)) z).add
    ((smooth_at (smooth_core (by linarith : 0 < a/20) (by linarith : a/20 < a/10)) (z+c a)).add
      (smooth_at (seedCoefficient_contDiff (a/1000)) (z+p a)))

theorem smooth (ha : 0 < a) (z : Plane) : ContDiff ℝ (⊤ : ℕ∞) (W a z) :=
  vectorEquiv.contDiff.comp (raw_smooth ha z)

theorem div_raw (ha : 0 < a) (z x : Plane) :
    FlowAnalysis.PhysicalStress.divergence (raw a z) x = 0 := by
  have h₁ := smooth_core (by linarith : 0 < 2*a) (by linarith : 2*a < 5*a/2)
  have h₂ := smooth_core (by linarith : 0 < a/20) (by linarith : a/20 < a/10)
  have h₃ := seedCoefficient_contDiff (a/1000)
  have hA := smooth_at h₁ z
  have hM := smooth_at h₂ (z+c a)
  have hC := smooth_at h₃ (z+p a)
  unfold raw
  rw [FlowAnalysis.LinearizedReturn.physical_divergence_add hA (hM.add hC),
    FlowAnalysis.LinearizedReturn.physical_divergence_add hM hC,
    div_at h₁,div_at h₂,div_at h₃,add_zero,add_zero]

theorem solenoidal (ha : 0 < a) (z x : Plane) : divergence (W a z) x = 0 := by
  have h := (raw_smooth ha z).differentiable (by simp) x
  have e₁ : fderiv ℝ (fun q => (raw a z q).1) x =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ (raw a z) x) :=
    h.hasFDerivAt.fst.fderiv
  have e₂ : fderiv ℝ (fun q => (raw a z q).2) x =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ (raw a z) x) :=
    h.hasFDerivAt.snd.fderiv
  have hd := div_raw ha z x
  unfold FlowAnalysis.PhysicalStress.divergence FlowAnalysis.PhysicalStress.directional at hd
  rw [e₁,e₂] at hd
  unfold divergence W
  rw [Fin.sum_univ_two,fderiv_comp _ (vectorEquiv.differentiable _) h,vectorEquiv.fderiv]
  simpa [vectorEquiv,vector,axis] using hd
theorem c_radius (a : ℝ) : sq (c a) = a^2 := by simp [sq,c]

theorem p_radius (a : ℝ) : sq (p a) = a^2 := by
  unfold sq p
  simp only [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem separation (a : ℝ) : sq (c a - p a) = a^2 := by
  simp only [sq,c,p,Prod.fst_sub,Prod.snd_sub,zero_sub,neg_sq,
    div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem offset_bound (x d : Plane) : sq x ≤ 2 * sq (x-d) + 2 * sq d := by
  simp only [sq,Prod.fst_sub,Prod.snd_sub]
  nlinarith [sq_nonneg (x.1 - 2*d.1),sq_nonneg (x.2 - 2*d.2)]

theorem outside (ha : 0 < a) (z x : Plane) (hx : (5*a/2)^2 ≤ sq (x-z)) :
    W a z x = 0 := by
  have hfar (d : Plane) (hd : sq d = a^2) :
      a^2 ≤ sq (x - (z+d)) := by
    have hb := offset_bound (x-z) d
    rw [hd,show x-z-d = x-(z+d) by abel] at hb
    nlinarith [sq_nonneg a]
  have hA : coreCut (2*a) (5*a/2) (sq (x-z)) = 0 := by
    apply χ_zero
    have h := Real.sqrt_le_sqrt hx
    rwa [Real.sqrt_sq (by positivity : 0 ≤ 5*a/2)] at h
  have hM : coreCut (a/20) (a/10) (sq (x-(z+c a))) = 0 := by
    apply χ_zero
    have hs := Real.sqrt_le_sqrt (hfar (c a) (c_radius a))
    rw [Real.sqrt_sq ha.le] at hs
    linarith
  have hC : seedCoefficient (a/1000) (sq (x-(z+p a))) = 0 :=
    seedCoefficient_zero (by nlinarith [hfar (p a) (p_radius a),sq_nonneg a])
  simp only [W, Function.comp_apply, raw, atCentre, spin, ← sub_eq_add_neg, hA, hM, hC, neg_zero, zero_mul]
  simp

theorem nonzero (ha : 0 < a) (z : Plane) : W a z (z + c a) ≠ 0 := by
  have hA : coreCut (2*a) (5*a/2) (sq (c a)) = 1 := by
    unfold coreCut
    rw [c_radius,Real.sqrt_sq ha.le]
    exact χ_one (by linarith) (by linarith)
  have hC : seedCoefficient (a/1000) (sq (c a - p a)) = 0 := by
    rw [separation]
    exact seedCoefficient_zero (by nlinarith [sq_nonneg a])
  have hw : raw a z (z + c a) = (0,a) := by
    simp only [raw,atCentre,← sub_eq_add_neg,add_sub_cancel_left,
      sub_self,add_sub_add_left_eq_sub,spin,hA,hC]
    simp [c]
  intro he
  have hz : raw a z (z + c a) = 0 :=
    vectorEquiv.injective (he.trans (map_zero vectorEquiv).symm)
  exact ha.ne' (by simpa [hw] using congrArg Prod.snd hz)

theorem support (ha : 0 < a) (z : Plane) :
    tsupport (W a z) ⊆ {x | sq (x-z) ≤ (5*a/2)^2} := by
  apply closure_minimal
  · intro x hx
    exact le_of_not_gt (fun h => hx (outside ha z x h.le))
  · have h : Continuous (fun x : Plane => sq (x-z)) :=
      ((continuous_fst.sub continuous_const).pow 2).add
        ((continuous_snd.sub continuous_const).pow 2)
    exact isClosed_le h continuous_const

theorem box_bound (ha : 0 < a) (z : Plane) :
    tsupport (W a z) ⊆ Metric.closedBall z (5*a/2) := by
  intro x hx
  have h : (x-z).1 ^ 2 + (x-z).2 ^ 2 ≤ (5*a/2)^2 := support ha z hx
  rw [Metric.mem_closedBall,dist_eq_norm,norm_prod_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x-z).2]) (by positivity),
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x-z).1]) (by positivity)⟩

theorem compact (ha : 0 < a) (z : Plane) : HasCompactSupport (W a z) :=
  (isCompact_closedBall z _).of_isClosed_subset (isClosed_tsupport _) (box_bound ha z)

theorem localized (ha : 0 < a) {z : Plane} {ω : Set Plane}
    (hω : ∀ x, sq (x-z) < (3*a)^2 → x ∈ ω) : tsupport (W a z) ⊆ ω := by
  intro x hx
  have h : sq (x-z) ≤ (5*a/2)^2 := support ha z hx
  exact hω x (by nlinarith [sq_pos_of_pos ha])

/-- The choice of centre and scale depends only on the open region. -/
theorem choose_disk {ω : Set Plane} (ho : IsOpen ω) (hn : ω.Nonempty) :
    ∃ z : Plane, ∃ a : ℝ, 0 < a ∧ ∀ x, sq (x-z) < (3*a)^2 → x ∈ ω := by
  obtain ⟨z,hz⟩ := hn
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp ho z hz
  refine ⟨z,r/4,by positivity,?_⟩
  intro x hx
  apply hsub
  rw [Metric.mem_ball,dist_eq_norm]
  apply lt_of_le_of_lt _ (show 3*(r/4) < r by linarith)
  rw [norm_prod_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  unfold sq at hx
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x-z).2]) (by positivity),
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x-z).1]) (by positivity)⟩

end Planar.Profile
