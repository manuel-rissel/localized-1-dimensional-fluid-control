module
public import SingleControl.HeightTopologyPaths
public import SingleControl.InletExceptional
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Algebra.Module.Cardinality

/-! # Generic inlets with no constant subintervals -/

@[expose] public noncomputable section
namespace SingleControl.HeightTopology
open Set Filter TopologicalSpace Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet
open scoped ContDiff Topology Distributions

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c}


def Varies (p : Densities c) (a b : ℝ) : Prop :=
  ∃ x ∈ Ioo a b, ∃ y ∈ Ioo a b, p.u x ≠ p.u y

def NoPlateau (p : Densities c) : Prop :=
  ∀ a b : ℝ, a < b → Ioo a b ⊆ Ioo 0 c.L → Varies p a b

def Asymmetric (p : Densities c) : Prop := ¬ ∀ x, p.u (c.L-x) = p.u x

theorem NoPlateau.overlap {φ : ℝ → ℝ} (h : NoPlateau p) (ht : Trace c φ)
    (hn : φ ≠ 0) : Overlap p φ := by
  obtain ⟨a,b,hab,hs⟩ := ht.interval hn
  obtain ⟨x,hx,y,hy,hne⟩ := h a b hab (hs.trans inter_subset_left)
  exact by_contra fun ho => hne (plateau_of_no_overlap ho hs x hx y hy)

theorem Asymmetric.test {φ : ℝ → ℝ} (h : Asymmetric p) (hp : NoPlateau p)
    (ht : Trace c φ) (hn : φ ≠ 0) : InletTest p φ :=
  ⟨hp.overlap ht hn, fun he => h he.1⟩

theorem u_continuous (c : Arcs Ω Γ) (x : ℝ) : Continuous (fun p : Densities c => p.u x) :=
  continuous_inlet.eval continuous_const

theorem asymmetric_open (c : Arcs Ω Γ) : IsOpen {p : Densities c | Asymmetric p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨x,hx⟩ := not_forall.mp (show Asymmetric p from hp)
  filter_upwards [(isOpen_ne_fun (u_continuous c (c.L-x)) (u_continuous c x)).mem_nhds hx]
    with r hr
  exact fun he => hr (he x)

theorem varies_open (c : Arcs Ω Γ) (a b : ℝ) : IsOpen {p : Densities c | Varies p a b} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨x,hx,y,hy,hne⟩
  filter_upwards [(isOpen_ne_fun (u_continuous c x) (u_continuous c y)).mem_nhds hne] with r hr
  exact ⟨x,hx,y,hy,hr⟩

theorem noPlateau_gdelta (c : Arcs Ω Γ) : IsGδ {p : Densities c | NoPlateau p} := by
  let G (a b : ℚ) := {p : Densities c | (a : ℝ) < b → Ioo (a:ℝ) b ⊆ Ioo 0 c.L → Varies p a b}
  have he : {p : Densities c | NoPlateau p} = ⋂ a : ℚ, ⋂ b : ℚ, G a b := by
    ext p
    simp only [mem_ofPred_eq,mem_iInter,G]
    refine ⟨fun h a b => h a b,?_⟩
    intro h a b hab hs
    obtain ⟨u,hau,hub⟩ := exists_rat_btwn hab
    obtain ⟨v,huv,hvb⟩ := exists_rat_btwn hub
    have hi := Ioo_subset_Ioo hau.le hvb.le
    obtain ⟨x,hx,y,hy,hxy⟩ := h u v huv (hi.trans hs)
    exact ⟨x,hi hx,y,hi hy,hxy⟩
  rw [he]
  refine IsGδ.iInter fun a => IsGδ.iInter_of_isOpen fun b => ?_
  by_cases h : (a:ℝ) < b ∧ Ioo (a:ℝ) b ⊆ Ioo 0 c.L
  · simpa only [G,h.1,h.2,true_implies] using varies_open c a b
  have hg : G a b = univ := eq_univ_of_forall fun _ hab hi => (h ⟨hab,hi⟩).elim
  rw [hg]
  exact isOpen_univ

theorem ratio_nearby (p : Densities c) {U : Set (Densities c)} (hU : U ∈ 𝓝 p) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ P : Ioo 0 δ → Densities c, RatioFamily P ∧
      ∀ i, P i ∈ U ∧ (P i).v = p.v := by
  obtain ⟨l,r,h₀,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((variations p contDiff_id).and (vary_inlet p contDiff_id hU))
  have hh (i : Ioo (0:ℝ) r) : 0 < mass p id i ∧
      ∃ q : Densities c, q ∈ U ∧ q.v = p.v ∧
      q.u = fun y => changed p id i y / mass p id i := by
    obtain ⟨⟨hm,q,hv,hu⟩,h⟩ := hs (show i.val ∈ Ioo l r from ⟨h₀.1.trans i.property.1,i.property.2⟩)
    exact ⟨hm,q,h q hv hu,hv,hu⟩
  choose P hP using fun i => (hh i).2
  refine ⟨r,h₀.2,P,?_,fun i => ⟨(hP i).1,(hP i).2.1⟩⟩
  refine ratio_of_affine (R := id) (A := fun i => 1 / mass p id i)
    (B := fun i => i.val / mass p id i) p.in_pos (.inl (strictMono_id.strictMonoOn _))
    (fun i x _ => ?_) (fun i j hij => ?_)
  · simp only [(hP i).2.2,SingleControl.Inlet.changed]
    ring
  rw [div_mul_div_comm,div_mul_div_comm,← sub_div,one_mul,mul_one]
  exact div_ne_zero (sub_ne_zero.mpr (fun he => hij (Subtype.ext he)))
    (mul_ne_zero (hh i).1.ne' (hh j).1.ne')

theorem inlet_closure (p : Densities c) :
    p ∈ closure {r : Densities c | r.v = p.v ∧ Asymmetric r ∧ NoPlateau r} := by
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨δ,hδ,P,hr,hP⟩ := ratio_nearby p hU
  have hc := hr.even.countable.union (countable_iUnion fun x : ℚ =>
    countable_iUnion fun y : ℚ => (hr.equal_at x y).countable)
  have hd := (hc.image Subtype.val).dense_compl ℝ
  obtain ⟨s,hn,hs⟩ := hd.inter_nhds_nonempty (isOpen_Ioo.mem_nhds
    (nonempty_Ioo.mpr hδ).choose_spec)
  let i : Ioo (0:ℝ) δ := ⟨s,hs⟩
  refine ⟨P i,(hP i).1,(hP i).2,fun he => hn ⟨i,Or.inl he,rfl⟩,?_⟩
  intro a b hab hsub
  obtain ⟨x,hxa,hxb⟩ := exists_rat_btwn hab
  obtain ⟨y,hxy,hyb⟩ := exists_rat_btwn hxb
  have hx : (x : ℝ) ∈ Ioo a b := ⟨hxa,hxb⟩
  have hy : (y : ℝ) ∈ Ioo a b := ⟨hxa.trans hxy,hyb⟩
  exact ⟨x,hx,y,hy,fun he => hn ⟨i,Or.inr (mem_iUnion.mpr
    ⟨x,mem_iUnion.mpr ⟨y,hsub hx,hsub hy,hxy,he⟩⟩),rfl⟩⟩

theorem inlet_generic (c : Arcs Ω Γ) (v : ℝ → ℝ) :
    IsGδ {p : {p : Densities c | p.v = v} | Asymmetric p.val ∧ NoPlateau p.val} ∧
    Dense {p : {p : Densities c | p.v = v} | Asymmetric p.val ∧ NoPlateau p.val} :=
  ⟨((asymmetric_open c).isGδ.inter (noPlateau_gdelta c)).preimage continuous_subtype_val,
   fixed_outlet_dense (A := {p : Densities c | Asymmetric p ∧ NoPlateau p}) inlet_closure v⟩

end SingleControl.HeightTopology
