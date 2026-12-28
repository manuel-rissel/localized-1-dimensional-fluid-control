module
public import SingleControl.HeightTopologyData
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! # Joint openness of the isolated height criterion -/

@[expose] public noncomputable section
namespace SingleControl.HeightTopology
open Set Filter TopologicalSpace Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet
open scoped ContDiff Topology Distributions

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c}

abbrev Data (c : Arcs Ω Γ) := Densities c × Signal c

theorem speed_eval : Continuous (fun z : Data c × ℝ => z.1.1.u z.2) :=
  continuous_speed.comp (continuous_fst.fst.prodMk continuous_snd)

theorem slope_eval : Continuous (fun z : Data c × ℝ => deriv z.1.1.u z.2) :=
  continuous_slope.comp (continuous_fst.fst.prodMk continuous_snd)

theorem weight_eval : Continuous (fun z : Data c × ℝ => weight z.1.1 z.1.2 z.2) :=
  ((continuous_fst.snd.eval continuous_snd).mul slope_eval).mul slope_eval.abs

variable {x y : ℝ} {z : Data c}

/-- Rolle's theorem excludes a second nearby preimage uniformly for
all nearby profiles. The distinguished preimage itself is kept fixed. -/
theorem no_second_root (h : deriv z.1.u x ≠ 0) :
    ∀ᶠ w : Data c × ℝ in 𝓝 (z,x), w.1.1.u w.2 = w.1.1.u x → w.2 = x := by
  have he : ∀ᶠ w : Data c × ℝ in 𝓝 (z,x), deriv w.1.1.u w.2 ≠ 0 :=
    slope_eval.continuousAt.eventually_ne h
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨a,b,hx,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  have hm : A ×ˢ Ioo a b ∈ 𝓝 (z,x) := prod_mem_nhds hA (isOpen_Ioo.mem_nhds hx)
  filter_upwards [hm] with w hw hu
  have hd (t : ℝ) (ht : t ∈ Ioo a b) : deriv w.1.1.u t ≠ 0 :=
    hAB (show (w.1,t) ∈ A ×ˢ B from ⟨hw.1,hi ht⟩)
  have hc := w.1.1.smooth_u.continuous
  rcases lt_trichotomy w.2 x with h|h|h
  · obtain ⟨t,ht,h₀⟩ := exists_deriv_eq_zero h hc.continuousOn hu
    exact (hd t ⟨hw.2.1.trans ht.1,ht.2.trans hx.2⟩ h₀).elim
  · exact h
  obtain ⟨t,ht,h₀⟩ := exists_deriv_eq_zero h hc.continuousOn hu.symm
  exact (hd t ⟨hx.1.trans ht.1,ht.2.trans hw.2.2⟩ h₀).elim

def Separated (x : ℝ) (z : Data c) (y : ℝ) : Prop :=
  z.1.u y = z.1.u x → deriv z.1.u y ≠ 0 ∧
    (x ≠ y → weight z.1 z.2 x ≠ weight z.1 z.2 y)

theorem stable_pair (hy : Separated x z y) :
    ∀ᶠ w : Data c × ℝ in 𝓝 (z,y), Separated x w.1 w.2 := by
  have hp : Continuous (fun w : Data c × ℝ => (w.1,x)) := continuous_fst.prodMk continuous_const
  by_cases he : z.1.u y = z.1.u x
  · have hd : ∀ᶠ w : Data c × ℝ in 𝓝 (z,y), deriv w.1.1.u w.2 ≠ 0 :=
      slope_eval.continuousAt.eventually_ne (hy he).1
    by_cases hxy : x = y
    · subst y
      filter_upwards [hd,no_second_root (hy he).1] with w hw hw' h
      exact ⟨hw,fun hn => (hn (hw' h).symm).elim⟩
    have hw := (isOpen_ne_fun (weight_eval.comp hp) weight_eval).eventually_mem
      (show (z,y) ∈ _ from (hy he).2 hxy)
    exact (hd.and hw).mono fun _ h _ => ⟨h.1,fun _ => h.2⟩
  have hu := (isOpen_ne_fun speed_eval (speed_eval.comp hp)).eventually_mem
    (show (z,y) ∈ _ from he)
  exact hu.mono fun _ h hh => (h hh).elim

/-- The perturbed profile may use the new height at the chosen
preimage. The compactness step controls every other preimage. -/
theorem height_open (c : Arcs Ω Γ) : IsOpen {z : Data c | HeightTest z.1 z.2} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨t,ht,hr,i,hn,hw⟩
  have hx := positive_preimage z.1 ht i.property
  have he (y : ℝ) : Separated i.val z y := by
    intro h
    have hu := h.trans i.property
    exact ⟨hr y hu,fun hne => hw ⟨y,hu⟩ (fun hji => hne (congrArg Subtype.val hji))⟩
  have hs : ∀ᶠ w in 𝓝 z, ∀ y ∈ Icc 0 c.L, Separated i.val w y :=
    isCompact_Icc.eventually_forall_of_forall_eventually
      (P := Separated i.val) (fun y _ => stable_pair (he y))
  have h₀ := (weight_eval.comp (continuous_id'.prodMk continuous_const :
    Continuous (fun w : Data c => (w,i.val)))).continuousAt.eventually_ne (x := z) hn
  filter_upwards [hs,h₀] with w hh hy
  have hv := w.1.in_pos i.val hx
  refine ⟨_,hv,fun y h => (hh y (Ioo_subset_Icc_self (positive_preimage _ hv h)) h).1,
    ⟨i.val,rfl⟩,hy,?_⟩
  intro j hj
  exact (hh j.val (Ioo_subset_Icc_self (positive_preimage _ hv j.property)) j.property).2
    (fun h => hj (Subtype.ext h))

end SingleControl.HeightTopology
