module
public import SingleControl.InvisibleFirst
public import SingleControl.InvisibleActive
public import SingleControl.InvisibleUnique
public import SingleControl.ConstantCurl
public import Boundary.HarmonicHopf

/-! # Exact adjustment of the constant-curl observation when the harmonic mean is nonzero -/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}

open EndpointRank Planar.ArcControl

variable {c : Arcs Ω Γ} {φ : ℝ → ℝ} {a : ℝ}

def observe (dom : Domain Ω Γ) : X Ω →L[ℝ] ℝ :=
  (innerSL ℝ (val Ω (Wall.KOne dom))).comp (val Ω)

theorem observe_apply (dom : Domain Ω Γ) (x : X Ω) :
    observe dom x = ⟪val Ω x,val Ω (Wall.KOne dom)⟫_ℝ := by rw [real_inner_comm]; rfl

def mass (dom : Domain Ω Γ) : Scalar Ω →L[ℝ] ℝ :=
  innerSL ℝ (curl Ω (Wall.KOne dom))

theorem integral_apply (dom : Domain Ω Γ) (Z : Scalar Ω) : mass dom Z = ∫ x in Ω,Z x := by
  change ⟪curl Ω (Wall.KOne dom),Z⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Wall.curl_KOne dom] with x hx
  rw [hx,Real.inner_apply,one_mul]

theorem observe_mode (dom : Domain Ω Γ) (m : DirichletModes Ω) (i : m.ι) :
    mass dom (m.e i) =
      m.l i * observe dom (reconstruction dom.curl_bijective (m.e i)) := by
  change ⟪curl Ω (Wall.KOne dom),m.e i⟫_ℝ = _
  have h := m.velocity_curl dom.isOpen (h2_of_smooth dom.isOpen dom.bounded dom.smooth)
    dom.curl_bijective i
  rw [map_smul,map_smul] at h
  rw [real_inner_comm,dom.curl_coeff,← h,real_inner_smul_left,observe_apply,← mul_assoc,
    neg_mul_neg,Real.mul_self_sqrt (m.pos i).le]

theorem mass_block (dom : Domain Ω Γ) (m : DirichletModes Ω) (Z : Scalar Ω) (r : ℝ) :
    mass dom (block m r Z) =
      r * observe dom (reconstruction dom.curl_bijective (block m r Z)) := by
  rw [block_apply,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,observe_mode,(level_mem m).mp hi]
  ring

theorem observe_block (dom : Domain Ω Γ) (m : DirichletModes Ω) (Z : Scalar Ω)
    {r : ℝ} (hr : r ∈ range m.l) :
    ⟪val Ω (reconstruction dom.curl_bijective (block m r Z)),val Ω (Wall.KOne dom)⟫_ℝ =
      r⁻¹ * ∫ x in Ω,(block m r Z) x := by
  obtain ⟨i,rfl⟩ := hr
  rw [← observe_apply,← integral_apply,mass_block,inv_mul_cancel_left₀ (m.pos i).ne']

theorem observe_full (dom : Domain Ω Γ) (m : DirichletModes Ω) (Z : Scalar Ω)
    (h : (∫ x in Ω,Z x) ≠ 0) :
    images m ((observe dom).comp (reconstruction dom.curl_bijective).toContinuousLinearMap) Z = ⊤ := by
  let K := images m ((observe dom).comp (reconstruction dom.curl_bijective).toContinuousLinearMap) Z
  have hn : ∃ r, mass dom (block m r Z) ≠ 0 := by
    by_contra! he
    rw [← integral_apply dom] at h
    exact h (((block_sum m Z).mapL (mass dom)).unique (by simp [he]))
  obtain ⟨r,hr⟩ := hn
  have hb := block_ne m (z := Z) (r := r) (fun e => hr (by simp [e]))
  let d := observe dom (reconstruction dom.curl_bijective (block m r Z))
  have hd : d ≠ 0 := by
    rw [mass_block] at hr
    exact right_ne_zero_of_mul hr
  have hm : d ∈ K := Submodule.subset_span ⟨_,hb,rfl⟩
  apply top_unique
  intro x _
  have he := K.smul_mem (x/d) hm
  rw [smul_eq_mul,div_mul_cancel₀ _ hd] at he
  exact he

theorem adjustable (dom : Domain Ω Γ) (p : Densities c) (hφ : Inlet.Trace c φ)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T)
    (h : ∀ Z, HarmonicExtension c φ Z → (∫ x in Ω,Z x) ≠ 0) :
    ∃ u : ℝ → space a T true, Tendsto u (𝓝 0) (𝓝 0) ∧
      ∀ᶠ y in 𝓝 0, ∃ v, wallEnd p φ ν a T 0 0 (u y) v ∧
        ⟪val Ω v,val Ω (Wall.KOne dom)⟫_ℝ = y := by
  obtain ⟨Z,P,hZ,_,he,hp⟩ := first_variation (E := ℝ) dom p hφ hν ha hat
  obtain ⟨m⟩ := dirichlet_modes dom.isOpen dom.bounded
  obtain ⟨u,hu,hw⟩ := (hp m (observe dom)).2.2 (observe_full dom m Z (h _ hZ))
  refine ⟨u,hu,?_⟩
  filter_upwards [hw] with y hy
  exact ⟨_,(he _ _).mpr rfl,(observe_apply _ _).symm.trans hy⟩

theorem mean_pos (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0)
    (h : ∀ y, 0 ≤ φ y) {Z : Scalar Ω} (hZ : HarmonicExtension c φ Z) :
    0 < ∫ x in Ω,Z x := by
  obtain ⟨s,hu,hs,hi,ho⟩ := hZ
  have hw (x : Plane) (hx : x ∈ frontier Ω) : 0 ≤ s.ψ x := by
    by_cases hm : x ∈ c.ξ '' Ioo (0:ℝ) c.L
    · obtain ⟨y,hy,rfl⟩ := hm
      rw [hi _ hy]
      exact h _
    · rw [ho _ hx hm]
  obtain ⟨y,hy⟩ := hne
  have hy' : y ∈ Ioo 0 c.L := by_contra fun e => hy (hφ.off _ e)
  have hp : 0 < s.ψ (c.ξ y) := by rw [hi _ hy']; exact (h y).lt_of_ne (Ne.symm hy)
  have hd : c.d ∈ Icc c.d c.e := left_mem_Icc.mpr c.length_pos.le
  have hx : c.ξ c.d ∈ frontier Ω := by
    obtain ⟨A,_,hA⟩ := dom.arc
    exact (show Γ ⊆ frontier Ω by rw [hA]; exact inter_subset_right) (c.wall (Or.inr hd))
  have hx0 : s.ψ (c.ξ c.d) = 0 := by
    apply ho _ hx
    rintro ⟨z,hz,he⟩
    have hz' := c.inj (Or.inl (Ioo_subset_Icc_self hz)) (Or.inr hd) he
    exact (hz.2.trans c.gap).ne hz'
  have hh := (dom.harmonic_hopf s.smooth hu hw ⟨_,inlet_wall dom c hy',hp⟩ hx hx0).2
  let := Planar.WallData.finite dom
  have hm := Injection.continuous_mem dom s.smooth.continuous
  rw [integral_congr_ae hs]
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ (hm.integrable (by norm_num))).mpr
  · exact lt_of_lt_of_le (dom.isOpen.measure_pos volume dom.nonempty)
      (measure_mono (fun x hx => ⟨(hh x hx).ne',hx⟩))
  · exact ae_restrict_of_forall_mem dom.isOpen.measurableSet (fun x hx => (hh x hx).le)

theorem adjustable_of_mean (dom : Domain Ω Γ) (p : Densities c) (hφ : Inlet.Trace c φ)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) {Z : Scalar Ω}
    (hZ : HarmonicExtension c φ Z) (hm : (∫ x in Ω,Z x) ≠ 0) :
    ∃ u : ℝ → space a T true, Tendsto u (𝓝 0) (𝓝 0) ∧
      ∀ᶠ y in 𝓝 0, ∃ v, wallEnd p φ ν a T 0 0 (u y) v ∧
        ⟪val Ω v,val Ω (Wall.KOne dom)⟫_ℝ = y :=
  adjustable dom p hφ hν ha hat (fun _ h => (unique_extension dom hZ h) ▸ hm)

theorem extension_neg {Z : Scalar Ω} (hZ : HarmonicExtension c φ Z) :
    HarmonicExtension c (-φ) (-Z) := by
  obtain ⟨s,hu,hs,hi,ho⟩ := hZ
  refine ⟨scaleStream s (-1),scale_harmonic hu _,?_,?_,?_⟩
  · simpa only [scaleStream,neg_one_smul] using (Lp.coeFn_neg Z).trans hs.neg
  · intro y hy
    simp [scaleStream,hi y hy]
  · intro x hx hx'
    simp [scaleStream,ho x hx hx']

theorem one_sign (dom : Domain Ω Γ) (p : Densities c) (hφ : Inlet.Trace c φ)
    (hne : ∃ y, φ y ≠ 0) (h : (∀ y, 0 ≤ φ y) ∨ (∀ y, φ y ≤ 0))
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) :
    ∃ u : ℝ → space a T true, Tendsto u (𝓝 0) (𝓝 0) ∧
      ∀ᶠ y in 𝓝 0, ∃ v, wallEnd p φ ν a T 0 0 (u y) v ∧
        ⟪val Ω v,val Ω (Wall.KOne dom)⟫_ℝ = y := by
  apply adjustable dom p hφ hν ha hat
  intro Z hZ
  rcases h with h|h
  · exact (mean_pos dom hφ hne h hZ).ne'
  · have hn : Inlet.Trace c (-φ) := ⟨hφ.smooth.neg,fun y hy => by simp [hφ.off y hy]⟩
    obtain ⟨y,hy⟩ := hne
    have hm := mean_pos dom hn ⟨y,neg_ne_zero.mpr hy⟩
      (fun y => neg_nonneg.mpr (h y)) (extension_neg hZ)
    rw [← integral_apply dom,map_neg,integral_apply] at hm
    exact (neg_pos.mp hm).ne

theorem inlet_adjustable (dom : Domain Ω Γ) (p : Densities c)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) :
    ∃ u : ℝ → space a T true, Tendsto u (𝓝 0) (𝓝 0) ∧
      ∀ᶠ y in 𝓝 0, ∃ v, wallEnd p p.u ν a T 0 0 (u y) v ∧
        ⟪val Ω v,val Ω (Wall.KOne dom)⟫_ℝ = y :=
  one_sign dom p (Inlet.inlet_trace p)
    ⟨c.L/2,(p.in_pos _ ⟨half_pos c.pos,half_lt_self c.pos⟩).ne'⟩
    (Or.inl (Inlet.inlet_nonneg p)) hν ha hat

end SingleControl.Invisible
