module
public import SingleControl.PulseBackgroundCircuit
public import SingleControl.PulseTemplate

/-! # The C² norm on a periodic arclength circuit -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral.ExtensionBounds
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.WallData (Formula Wall Extension)
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Wall dom}
  {e : Extension c} {K M : ℝ} {f : ℝ → ℝ → ℝ}

theorem smooth_profile (hf : ContDiff ℝ ∞ (Function.uncurry f)) (t : ℝ) :
    ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)

def jet (c : Wall dom) (hf : ContDiff ℝ ∞ (Function.uncurry f)) (t : ℝ) :
    C(Icc (0:ℝ) c.L,ℝ) × C(Icc (0:ℝ) c.L,ℝ) × C(Icc (0:ℝ) c.L,ℝ) :=
  let hd := (contDiff_infty_iff_deriv.mp (smooth_profile hf t)).2
  let he := (contDiff_infty_iff_deriv.mp hd).2
  ⟨circuit c hf t,⟨fun s => deriv (f t) s,hd.continuous.comp continuous_subtype_val⟩,
    ⟨fun s => deriv (deriv (f t)) s,he.continuous.comp continuous_subtype_val⟩⟩

theorem jet_sup (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hp : ∀ t, Function.Periodic (f t) c.L) (t s : ℝ) :
    ‖f t s‖ ≤ ‖jet c hf t‖ := by
  obtain ⟨r,hr,he⟩ := c.covers (c.mem s)
  obtain ⟨n,hn⟩ := c.congr he.symm
  rw [hn,(hp t).zsmul n r]
  exact ((jet c hf t).1.norm_coe_le_norm ⟨r,Ico_subset_Icc_self hr⟩).trans
    (norm_fst_le (jet c hf t))

theorem jet_deriv (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hp : ∀ t, Function.Periodic (f t) c.L) (t s : ℝ) :
    ‖deriv (f t) s‖ ≤ ‖jet c hf t‖ := by
  obtain ⟨r,hr,he⟩ := c.covers (c.mem s)
  obtain ⟨n,hn⟩ := c.congr he.symm
  have hd := Pulse.Cylinder.periodic_deriv ((smooth_profile hf t).differentiable (by simp)) (hp t)
  rw [hn,hd.zsmul n r]
  exact ((jet c hf t).2.1.norm_coe_le_norm ⟨r,Ico_subset_Icc_self hr⟩).trans
    ((norm_fst_le (jet c hf t).2).trans (norm_snd_le (jet c hf t)))

theorem jet_bounds (h : Estimate Ω e.apply K)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hp : ∀ t, Function.Periodic (f t) c.L)
    {t : ℝ} (hm : ‖jet c hf t‖ ≤ M) (p : Plane) (hi : p ∈ closure Ω) :
    ‖lift e f t p‖ ≤ K*M ∧ ‖Spatial.gradient (lift e f t) p‖ ≤ ‖gradMap‖ * (K*M) := by
  have hm' := (norm_nonneg _).trans hm
  have h₀ := fun s => (jet_sup hf hp t s).trans hm
  have h₁ := fun s => (jet_deriv hf hp t s).trans hm
  refine ⟨h.sup hm' (f t) h₀ p hi,?_⟩
  exact (gradMap.le_opNorm (fderiv ℝ (e.apply (f t)) p)).trans
    (mul_le_mul_of_nonneg_left (h.slope hm' _ (smooth_profile hf t) h₀ h₁ p hi)
      (norm_nonneg _))

theorem jet_increment (h : Estimate Ω e.apply K)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hp : ∀ t, Function.Periodic (f t) c.L)
    (x y : ℝ) (p : Plane) (hi : p ∈ closure Ω) :
    ‖lift e f y p - lift e f x p‖ ≤ K * dist (jet c hf y) (jet c hf x) := by
  refine (lift_increment h hf hp x y p hi).trans (mul_le_mul_of_nonneg_left ?_ h.nonneg)
  rw [Prod.dist_eq]
  exact le_max_left _ _

end SingleControl.ImpulseGeneral.ExtensionBounds
