module
public import Boundary.GreenArc
public import Boundary.GreenTangent
public import Boundary.GreenLocalize
public import Boundary.GreenTransport
public import Boundary.GreenCoordinates

/-!
# Green's formula for a flux supported on the control arc

Localize the ambient test, keeping the vector field fixed. On the
controlled arc use the original label as the second coordinate. On the
rest of the wall any positive chart suffices, since the field is tangent.
Interior tests give zero by integration over the whole plane.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary.Green
open Spatial Set MeasureTheory Filter
open scoped Topology ContDiff

private theorem div_integrable {Z : Plane → Plane}
    (h : ContDiff ℝ ∞ Z) (k : HasCompactSupport Z) : Integrable (div Z) := by
  have hc := (h.fderiv_right (m := ∞) (by simp)).continuous
  exact ((hc.clm_apply (continuous_const (y := ((1,0) : Plane)))).fst.integrable_of_hasCompactSupport
    ((k.fderiv_apply ℝ (1,0)).comp_left (g := Prod.fst) rfl)).add
    ((hc.clm_apply (continuous_const (y := ((0,1) : Plane)))).snd.integrable_of_hasCompactSupport
    ((k.fderiv_apply ℝ (0,1)).comp_left (g := Prod.snd) rfl))

theorem formula {Ω Γ : Set Plane} {c : Chart Ω Γ} (dom : Domain Ω Γ)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    {X : Plane → Plane} {g : ℝ → ℝ} (hx : ContDiff ℝ ∞ X)
    (hg : ContinuousOn g (Ioo 0 5)) (hp : ∀ y ∉ Icc (1:ℝ) 4, g y = 0)
    (hf : ∀ y ∈ Ioo (0:ℝ) 5, Transit.dot (c.n y 0,c.n y 1) (X (c.ξ y)) = g y / c.rate y)
    (ho : ∀ x ∈ frontier Ω, x ∉ c.ξ '' Icc (1:ℝ) 4 → ∃ ρ : Plane → ℝ,
      ContDiff ℝ ∞ ρ ∧ gradient ρ x ≠ 0 ∧ (∀ᶠ z in 𝓝 x, z ∈ Ω ↔ ρ z < 0) ∧
      fderiv ℝ ρ x (X x) = 0)
    (q : Plane → ℝ) (hq : ContDiff ℝ ∞ q) (hk : HasCompactSupport q) :
    (∫ x in Ω, div (fun z => q z • X z) x) = ∫ y in Ioo (0:ℝ) 5, q (c.ξ y) * g y := by
  have hi : Icc (1:ℝ) 4 ⊆ Ioo (0:ℝ) 5 := Icc_subset_Ioo (by norm_num) (by norm_num)
  have hright {a : Plane → ℝ} (ha : Continuous a) :
      IntegrableOn (fun y => a (c.ξ y) * g y) (Ioo (0:ℝ) 5) := by
    apply Integrable.integrableOn
    have hc := (ha.comp_continuousOn c.smooth.continuousOn).mul hg
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero
      ((hc.mono hi).integrableOn_compact isCompact_Icc)
    intro y hy
    simp [hp y hy]
  have zero {a : Plane → ℝ} (ha : ∀ y ∈ Icc (1:ℝ) 4, a (c.ξ y) = 0) :
      (∫ y in Ioo (0:ℝ) 5, a (c.ξ y) * g y) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y _
    by_cases h : y ∈ Icc (1:ℝ) 4
    · rw [ha _ h,zero_mul]
    · rw [hp _ h,mul_zero]
  refine localize (fun a => (∫ x in Ω, div (fun z => a z • X z) x) =
    ∫ y in Ioo (0:ℝ) 5, a (c.ξ y) * g y) ?_ ?_ ?_ q hq hk
  · simp [div]
  · intro a b ha hb ka kb ea eb
    have he : div (fun z => (a+b) z • X z) = fun z =>
        div (fun x => a x • X x) z + div (fun x => b x • X x) z := by
      funext z
      have h := (((ha.smul hx).differentiable (by simp) z).hasFDerivAt.add
        ((hb.smul hx).differentiable (by simp) z).hasFDerivAt).fderiv
      change div ((a+b) • X) z = div (a • X) z + div (b • X) z
      simp only [add_smul,div,h,add_apply,Prod.fst_add,Prod.snd_add]
      ring
    rw [he]
    change (∫ x in Ω, div (a • X) x + div (b • X) x) = _
    simp only [Pi.add_apply,add_mul]
    rw [integral_add (div_integrable (ha.smul hx) ka.smul_right).integrableOn
      (div_integrable (hb.smul hx) kb.smul_right).integrableOn,
      integral_add (hright ha.continuous) (hright hb.continuous)]
    exact congrArg₂ (· + ·) ea eb
  intro x
  by_cases hxw : x ∈ frontier Ω
  · by_cases hc : x ∈ c.ξ '' Icc (1:ℝ) 4
    · obtain ⟨y,hy,rfl⟩ := hc
      obtain ⟨p,hu,hc⟩ := arc_patch ht (hi hy)
      refine ⟨p.U,p.openU.mem_nhds hu,?_⟩
      intro a ha ka hs
      exact (p.transport dom.isOpen (ha.smul hx) ka.smul_right
        ((tsupport_smul_subset_left a X).trans hs)).trans (p.arc_flux ht hc hf hs)
    · obtain ⟨p,hu⟩ := wall_patch dom hxw
      refine ⟨p.U ∩ (c.ξ '' Icc (1:ℝ) 4)ᶜ,inter_mem (p.openU.mem_nhds hu)
        (c.compact_subarc.isClosed.isOpen_compl.mem_nhds hc),?_⟩
      intro a ha ka hs
      have hz (z : Plane) (hz : z ∈ c.ξ '' Icc (1:ℝ) 4) : a z = 0 :=
        Function.notMem_support.mp fun hm => (hs (subset_tsupport a hm)).2 hz
      rw [zero (a := a) (fun t ht' => hz _ ⟨t,ht',rfl⟩)]
      refine (p.transport dom.isOpen (ha.smul hx) ka.smul_right
        ((tsupport_smul_subset_left a X).trans (hs.trans inter_subset_left))).trans ?_
      refine Eq.trans ?_ (integral_zero ℝ ℝ (μ := volume))
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      by_cases hy : (0,y) ∈ p.V
      · rw [indicator_of_mem hy]
        by_cases hb : p.B (0,y) ∈ c.ξ '' Icc (1:ℝ) 4
        · simp [piola,hz _ hb]
        · exact p.tangent ho a y hy hb
      · simp [indicator_of_notMem hy]
  by_cases hi' : x ∈ Ω
  · refine ⟨Ω,dom.isOpen.mem_nhds hi',?_⟩
    intro a ha ka hs
    rw [zero (a := a) (fun t ht' => c.interior_test ha.continuous hs (hi ht'))]
    have hh := (tsupport_smul_subset_left a X).trans hs
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans
      (full_div (ha.smul hx) ka.smul_right)
    intro z hz
    simp [div,fderiv_of_notMem_tsupport ℝ (mt (@hh z) hz)]
  have hn : x ∉ closure Ω := fun h => hxw ⟨h,fun he => hi' (interior_subset he)⟩
  refine ⟨(closure Ω)ᶜ,isClosed_closure.isOpen_compl.mem_nhds hn,?_⟩
  intro a ha ka hs
  rw [zero (a := a) (fun t ht' => Function.notMem_support.mp
    fun hm => hs (subset_tsupport a hm) (c.wall (c.image (hi ht'))).1)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro z hz
  have hn' : z ∉ tsupport (fun w => a w • X w) :=
    fun hm => hs (tsupport_smul_subset_left a X hm) (subset_closure hz)
  simp [div,fderiv_of_notMem_tsupport ℝ hn']

end LocalizedBoundary.Green
