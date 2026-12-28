module
public import SingleControl.HeightTopologyFailure

/-! # Smooth perturbation of the outlet with fixed inlet -/

@[expose] public noncomputable section
namespace SingleControl.HeightTopology
open Set Filter TopologicalSpace Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet
open scoped ContDiff Topology Distributions

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c}


open MeasureTheory LocalizedBoundary SingleControl.Reflection Planar.InletProof

def OutletAsymmetric (p : Densities c) : Prop := ¬ ∀ x, p.v (c.d+c.e-x) = p.v x

theorem v_continuous (c : Arcs Ω Γ) (x : ℝ) : Continuous (fun p : Densities c => p.v x) :=
  continuous_outlet.eval continuous_const

theorem outlet_open (c : Arcs Ω Γ) : IsOpen {p : Densities c | OutletAsymmetric p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨x,hx⟩ := not_forall.mp (show OutletAsymmetric p from hp)
  filter_upwards [(isOpen_ne_fun (v_continuous c (c.d+c.e-x)) (v_continuous c x)).mem_nhds hx]
    with r hr
  exact fun he => hr (he x)

def outlet_mass (p : Densities c) (a : ℝ) := 1 + a * ∫ x, x * p.v x

theorem outlet_integral (p : Densities c) (a : ℝ) :
    (∫ x, (1 + a * x) * p.v x) = outlet_mass p a := by
  have hc : HasCompactSupport p.v :=
    HasCompactSupport.of_support_subset_isCompact (K := Icc c.d c.e) isCompact_Icc
      fun y hy => Ioo_subset_Icc_self (by_contra fun h => hy (p.out_off y h))
  have hi : Integrable p.v := p.smooth_v.continuous.integrable_of_hasCompactSupport hc
  have hj : Integrable (fun x => x * p.v x) :=
    (continuous_id.mul p.smooth_v.continuous).integrable_of_hasCompactSupport hc.mul_left
  simp only [add_mul,one_mul,mul_assoc,outlet_mass]
  rw [integral_add hi (hj.const_mul _),integral_const_mul,p.mass_v]

theorem vary_outlet (p : Densities c) {U : Set (Densities c)} (hU : U ∈ 𝓝 p) :
    ∃ (a : ℝ) (q : Densities c), 0 < a ∧ 0 < outlet_mass p a ∧
      q ∈ U ∧ q.u = p.u ∧ q.v = fun x => (1+a*x)*p.v x/outlet_mass p a := by
  obtain ⟨W,hW,hsub⟩ := (mem_nhds_induced profiles p U).mp hU
  let B : Window c.d c.e := ⟨fun x => x * p.v x,contDiff_id.mul p.smooth_v,
    fun x hx => by change x * p.v x = 0; rw [p.out_off x (fun h => hx (Ioo_subset_Icc_self h)),mul_zero]⟩
  let f (a : ℝ) := (inlet p,(outlet_mass p a)⁻¹ • (outlet p + a • B))
  have hm : Continuous (outlet_mass p) := continuous_const.add (continuous_id.mul continuous_const)
  have hf : ContinuousAt f 0 := continuousAt_const.prodMk_nhds
    ((hm.continuousAt.inv₀ (by simp [outlet_mass])).smul
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const)))
  have h₀ : f 0 = profiles p := by simp [f,outlet_mass,profiles]
  rw [← h₀] at hW
  obtain ⟨l,r,hlr,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (hf hW) (hm.continuousAt (lt_mem_nhds (show 0 < outlet_mass p 0 by simp [outlet_mass]))))
  obtain ⟨a,ha,ha'⟩ := exists_between hlr.2
  obtain ⟨hw,ha''⟩ := hs (show a ∈ Ioo l r from ⟨hlr.1.trans ha,ha'⟩)
  have hn : 0 < outlet_mass p a := ha''
  have hh : (∫ x, (1 + a * x) * p.v x / outlet_mass p a) = 1 := by
    rw [integral_div,outlet_integral,div_self hn.ne']
  let q : Densities c := ⟨p.u,fun x => (1+a*x)*p.v x/outlet_mass p a,p.smooth_u,
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).mul p.smooth_v).div_const _,
    p.in_pos,p.in_off,fun x hx => div_pos (mul_pos (add_pos one_pos
      (mul_pos ha ((c.pos.trans c.gap).trans hx.1))) (p.out_pos x hx)) hn,
    fun x hx => by rw [p.out_off x hx,mul_zero,zero_div],p.mass_u,hh⟩
  refine ⟨a,q,ha,hn,hsub ?_,rfl,rfl⟩
  have he : profiles q = f a := by
    refine Prod.ext rfl (DFunLike.ext _ _ ?_)
    intro x
    change (1+a*x)*p.v x/outlet_mass p a = (outlet_mass p a)⁻¹ * (p.v x + a * (x * p.v x))
    simp only [div_eq_inv_mul,add_mul,one_mul,mul_assoc]
  exact show profiles q ∈ W from he.symm ▸ hw

theorem outlet_closure (p : Densities c) :
    p ∈ closure {r : Densities c | r.u = p.u ∧ OutletAsymmetric r} := by
  by_cases he : ∀ x, p.v (c.d+c.e-x) = p.v x
  · apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨a,q,ha,hm,hq,hu,hv⟩ := vary_outlet p hU
    refine ⟨q,hq,hu,?_⟩
    intro hh
    let x := (2*c.d+c.e)/3
    have hx : x ∈ Ioo c.d c.e := by unfold x; constructor <;> linarith [c.length_pos]
    have h := hh x
    simp only [hv,he,div_left_inj' hm.ne',mul_left_inj' (p.out_pos x hx).ne',
      add_right_inj,mul_right_inj' ha.ne'] at h
    unfold x at h
    linarith [c.length_pos]
  exact subset_closure ⟨rfl,he⟩

theorem outlet_generic (c : Arcs Ω Γ) (u : ℝ → ℝ) :
    IsOpen {p : {p : Densities c | p.u = u} | OutletAsymmetric p.val} ∧
    Dense {p : {p : Densities c | p.u = u} | OutletAsymmetric p.val} := by
  refine ⟨(outlet_open c).preimage continuous_subtype_val,Subtype.dense_iff.mpr ?_⟩
  intro p hp
  refine closure_mono ?_ (outlet_closure p)
  rintro r ⟨he,hr⟩
  exact ⟨⟨r,he.trans hp⟩,hr,rfl⟩

theorem outlet_even {S : Mirror} {φ : ℝ → ℝ} (hS : Geometric S p φ) (x : ℝ) :
    p.v (c.d+c.e-x) = p.v x := by
  by_cases hx : x ∈ Ioo c.d c.e
  · have hy : c.d+c.e-x ∈ Ioo c.d c.e := by constructor <;> linarith [hx.1,hx.2]
    obtain ⟨_,_,hf,_⟩ := hS.arclength x (.inr hx)
    rw [flip_out hx,flux_out _ hy,flux_out _ hx] at hf
    exact hf
  have hy : c.d+c.e-x ∉ Ioo c.d c.e := fun h => hx ⟨by linarith [h.2],by linarith [h.1]⟩
  rw [p.out_off _ hx,p.out_off _ hy]

theorem OutletAsymmetric.controls (dom : Domain Ω Γ) {φ : ℝ → ℝ} (h : OutletAsymmetric p)
    (ht : Trace c φ) (ho : Overlap p φ) : LocalSaturation dom p φ ∧ Steering p φ := by
  have hn : NoReflection p φ :=
    noReflection_iff.mpr fun ⟨_,hS⟩ => h (outlet_even hS.geometric)
  have hc := reflection_criterion dom ht ho
  exact ⟨hc.1.mp hn,hc.2.1.mp hn⟩

end SingleControl.HeightTopology
