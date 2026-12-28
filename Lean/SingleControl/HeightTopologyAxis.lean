module
public import SingleControl.HeightTopologyOutlets

/-! # Only the reflection in the two arc midpoints can obstruct control -/

@[expose] public noncomputable section
namespace SingleControl.HeightTopology
open Set Filter TopologicalSpace Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet
open scoped ContDiff Topology Distributions

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c}


open LocalizedBoundary SingleControl.Reflection Planar.InletProof
open scoped InnerProductSpace
variable {φ : ℝ → ℝ} {S : Mirror}

theorem moment_reversed (p : Densities c) (φ : ℝ → ℝ) :
    (∫ x in (0:ℝ)..c.L, (x - c.L/2) * deriv (fun y => p.u (c.L-y)) x * φ (c.L-x)) =
      moment p φ := by
  let w (x : ℝ) := (x - c.L/2) * deriv p.u x * φ x
  have he (x : ℝ) : (x - c.L/2) * deriv (fun y => p.u (c.L-y)) x * φ (c.L-x) = w (c.L-x) := by
    have hd := ((p.smooth_u.differentiable (by simp) (c.L-x)).hasDerivAt.comp x
      ((hasDerivAt_id' x).const_sub c.L)).deriv
    change (x - c.L/2) * deriv (p.u ∘ fun y => c.L-y) x * φ (c.L-x) = _
    rw [hd]
    unfold w
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
  rfl

def reverses (S : Mirror) (c : Arcs Ω Γ) : Prop :=
  MapsTo S.act Ω Ω ∧ (∀ x ∈ Ioo 0 c.L, c.ξ (c.L-x) = S.act (c.ξ x)) ∧
    (∀ x ∈ Ioo c.d c.e, c.ξ (c.d+c.e-x) = S.act (c.ξ x))

def evenPair (p : Densities c) (φ : ℝ → ℝ) : Prop :=
  (∀ x, p.u (c.L-x) = p.u x) ∧ (∀ x, p.v (c.d+c.e-x) = p.v x) ∧
    ∀ x, φ (c.L-x) = -φ x

theorem geometric_iff (ht : Trace c φ) :
    Geometric S p φ ↔ reverses S c ∧ evenPair p φ := by
  constructor
  · intro h
    obtain ⟨hf,hφ⟩ := h.parity ht
    refine ⟨⟨h.maps,fun x hx => ?_,fun x hx => ?_⟩,hf,outlet_even h,hφ⟩
    · simpa only [flip_in hx] using (h.arclength x (.inl hx)).2.1
    simpa only [flip_out hx] using (h.arclength x (.inr hx)).2.1
  rintro ⟨⟨hm,hi,ho⟩,hf,hg,hφ⟩
  refine ⟨hm,?_⟩
  rintro x (hx|hx)
  · have hy : c.L-x ∈ Ioo 0 c.L := ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩
    refine ⟨_,Or.inl hy,hi x hx,?_,hφ x⟩
    rw [flux_in _ hy,flux_in _ hx,hf]
  have hy : c.d+c.e-x ∈ Ioo c.d c.e := by constructor <;> linarith [hx.1,hx.2]
  refine ⟨_,Or.inr hy,ho x hx,?_,?_⟩
  · rw [flux_out _ hy,flux_out _ hx,hg]
  rw [ht.off _ (fun h => (h.2.trans c.gap).not_ge hy.1.le),
    ht.off x (fun h => (h.2.trans c.gap).not_ge hx.1.le),neg_zero]

def inletMid (c : Arcs Ω Γ) := c.ξ (c.L/2)
def outletMid (c : Arcs Ω Γ) := c.ξ ((c.d+c.e)/2)
def chord (c : Arcs Ω Γ) := vectorEquiv (outletMid c) - vectorEquiv (inletMid c)

theorem chord_ne (c : Arcs Ω Γ) : chord c ≠ 0 := by
  intro h
  have hi : c.L/2 ∈ Icc 0 c.L := ⟨(half_pos c.pos).le,(half_lt_self c.pos).le⟩
  have ho : (c.d+c.e)/2 ∈ Icc c.d c.e := by constructor <;> linarith [c.length_pos]
  have he := c.inj (.inr ho) (.inl hi) (vectorEquiv.injective (sub_eq_zero.mp h))
  linarith [c.gap,hi.2,ho.1]

def directionAxis (c : Arcs Ω Γ) := ‖chord c‖⁻¹ • chord c

theorem direction_unit (c : Arcs Ω Γ) : ‖directionAxis c‖ = 1 := by
  rw [directionAxis,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (chord_ne c))]

def midpointReflection (c : Arcs Ω Γ) :=
  line (vectorEquiv (inletMid c)) (directionAxis c) (direction_unit c)

theorem fixed_midpoints (hr : reverses S c) :
    S.act (inletMid c) = inletMid c ∧ S.act (outletMid c) = outletMid c := by
  have hi := hr.2.1 (c.L/2) ⟨half_pos c.pos,half_lt_self c.pos⟩
  have ho := hr.2.2 ((c.d+c.e)/2) (by constructor <;> linarith [c.length_pos])
  rw [show c.L-c.L/2 = c.L/2 by ring] at hi
  rw [show c.d+c.e-(c.d+c.e)/2 = (c.d+c.e)/2 by ring] at ho
  exact ⟨hi.symm,ho.symm⟩

private theorem frame (u v : Vec) (hu : ‖u‖ = 1) :
    v = ⟪u,v⟫_ℝ • u + ⟪turn u,v⟫_ℝ • turn u := by
  have h : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have he := congrArg (fun z : ℝ => z^2) hu
    simpa [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two] using he
  ext i
  fin_cases i <;> simp [PiLp.inner_apply,Fin.sum_univ_two]
  · linear_combination -v 0 * h
  · linear_combination -v 1 * h

theorem unique_axis (hr : reverses S c) : S.act = (midpointReflection c).act := by
  obtain ⟨hi,ho⟩ := fixed_midpoints hr
  have hx := congrArg vectorEquiv hi
  have hy := congrArg vectorEquiv ho
  simp only [Mirror.act,vectorEquiv.apply_symm_apply,map_sub] at hx hy
  have he : S.L (directionAxis c) = directionAxis c := by
    rw [directionAxis,map_smul,chord,map_sub]
    congr 1
    have h := congrArg₂ (· - ·) hy hx
    rw [add_sub_add_right_eq_sub,sub_sub_sub_cancel_right] at h
    exact h
  have hL : S.L = (midpointReflection c).L := by
    let u := directionAxis c
    have hu := direction_unit c
    apply LinearIsometryEquiv.ext
    intro v
    change S.L v = (Submodule.span ℝ ({u} : Set Vec)).reflection v
    rw [Submodule.reflection_singleton_apply,hu,RCLike.ofReal_one,one_pow,div_one,two_smul]
    nth_rw 1 [frame u v hu]
    rw [map_add,map_smul,map_smul,he,S.anti,he,smul_neg]
    have hh := frame u v hu
    apply eq_sub_iff_add_eq.mpr
    calc
      _ = (⟪u,v⟫_ℝ • u + -(⟪turn u,v⟫_ℝ • turn u)) +
          (⟪u,v⟫_ℝ • u + ⟪turn u,v⟫_ℝ • turn u) := congrArg (_ + ·) hh
      _ = _ := by abel
  funext x
  unfold Mirror.act
  rw [← hL,map_sub,map_sub]
  change vectorEquiv.symm _ = vectorEquiv.symm (S.L (vectorEquiv x) -
    S.L (vectorEquiv (inletMid c)) + vectorEquiv (inletMid c))
  congr 1
  nth_rw 2 [← hx]
  abel

theorem axis_criterion (dom : Domain Ω Γ) (ht : Trace c φ) (ho : Overlap p φ) :
    Steering p φ ↔ ¬ (reverses (midpointReflection c) c ∧ evenPair p φ) := by
  rw [← (reflection_criterion dom ht ho).2.1,noReflection_iff]
  apply not_congr
  constructor
  · rintro ⟨S,hS⟩
    obtain ⟨hr,he⟩ := (geometric_iff ht).mp hS.geometric
    exact ⟨by simpa only [reverses,unique_axis hr] using hr,he⟩
  exact fun h => ⟨_,((geometric_iff ht).mpr h).symmetric⟩

end SingleControl.HeightTopology
