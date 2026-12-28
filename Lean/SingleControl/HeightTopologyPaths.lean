module
public import SingleControl.HeightTopologyOpen

/-! # Small variations in the relative smooth topology -/

@[expose] public noncomputable section
namespace SingleControl.HeightTopology
open Set Filter TopologicalSpace Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet
open scoped ContDiff Topology Distributions

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c}

variable {φ : Signal c} {g : ℝ → ℝ}

theorem trace_ne {φ : Signal c} (h : φ ≠ 0) : (⇑φ : ℝ → ℝ) ≠ 0 :=
  fun he => h (DFunLike.ext' he)

theorem vary_trace {A : Set (Signal c)} (φ B : Signal c)
    (h : ∀ δ : ℝ, 0 < δ → ∃ a ∈ Ioo (0:ℝ) δ, (φ + a • B) ∈ A) :
    φ ∈ closure A := by
  apply mem_closure_iff_nhds.mpr
  intro U hU
  have ho : Continuous (fun a : ℝ => φ + a • B) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hp : Tendsto (fun a : ℝ => φ + a • B) (𝓝 0) (𝓝 φ) := by
    simpa only [zero_smul,add_zero] using ho.tendsto 0
  obtain ⟨l,r,h₀,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hp hU)
  obtain ⟨a,ha,hh⟩ := h r h₀.2
  exact ⟨_,hsub ⟨h₀.1.trans ha.1,ha.2⟩,hh⟩

def direction (p : Densities c) (hg : ContDiff ℝ ∞ g) : Signal c :=
  of_trace (φ := fun y => g y * p.u y)
    ⟨hg.mul p.smooth_u,fun x hx => by rw [p.in_off _ hx,mul_zero]⟩

/-- The normalized perturbation converges in every derivative seminorm.
The outlet stays fixed. -/
theorem vary_inlet (p : Densities c) (hg : ContDiff ℝ ∞ g)
    {U : Set (Densities c)} (hU : U ∈ 𝓝 p) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∀ r : Densities c, r.v = p.v →
      r.u = (fun y => changed p g a y / mass p g a) → r ∈ U := by
  obtain ⟨W,hW,hsub⟩ := (mem_nhds_induced profiles p U).mp hU
  let f (a : ℝ) := ((mass p g a)⁻¹ • (inlet p + a • direction p hg),outlet p)
  have hm : Continuous (mass p g) := continuous_const.add (continuous_id.mul continuous_const)
  have hf : ContinuousAt f 0 :=
    ((hm.continuousAt.inv₀ (by simp [mass])).smul
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const))).prodMk_nhds continuousAt_const
  have h₀ : f 0 = profiles p := by simp [f,mass,profiles]
  rw [← h₀] at hW
  filter_upwards [hf hW] with a ha r hv hu
  apply hsub
  have he : profiles r = f a := by
    refine Prod.ext (DFunLike.ext _ _ ?_) (DFunLike.ext' hv)
    intro x
    change r.u x = (mass p g a)⁻¹ * (p.u x + a * (g x * p.u x))
    simp only [hu,changed,div_eq_inv_mul,add_mul,one_mul,mul_assoc]
  exact show profiles r ∈ W from he.symm ▸ ha

theorem varied_closure (p : Densities c) (hg : ContDiff ℝ ∞ g)
    {A : Set (Densities c)}
    (h : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < mass p g a ∧ ∃ r : Densities c,
      r.v = p.v ∧ (r.u = fun y => changed p g a y / mass p g a) ∧ r ∈ A) :
    p ∈ closure {r : Densities c | r.v = p.v ∧ r ∈ A} := by
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨a,⟨_,r,hv,hu,hr⟩,he⟩ :=
    (h.and ((vary_inlet p hg hU).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨r,he r hv hu,hv,hr⟩

theorem fixed_outlet_dense {A : Set (Densities c)}
    (h : ∀ p : Densities c, p ∈ closure {r : Densities c | r.v = p.v ∧ r ∈ A})
    (v : ℝ → ℝ) : Dense {r : {p : Densities c | p.v = v} | r.val ∈ A} := by
  apply Subtype.dense_iff.mpr
  intro p hp
  refine closure_mono ?_ (h p)
  rintro r ⟨he,hr⟩
  exact ⟨⟨r,he.trans hp⟩,hr,rfl⟩

theorem joint_dense {A : Set (Data c)}
    (h : ∀ p : Densities c, Dense {φ : Signal c | (p,φ) ∈ A}) : Dense A := by
  rintro ⟨p,φ⟩
  apply mem_closure_iff_nhds.mpr
  intro U hU
  have hc : Continuous (fun f : Signal c => (p,f)) := continuous_const.prodMk continuous_id'
  obtain ⟨f,hf,ha⟩ := mem_closure_iff_nhds.mp (h p φ) _ (hc.continuousAt (x := φ) hU)
  exact ⟨(p,f),hf,ha⟩

end SingleControl.HeightTopology
