module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Angular
public import Boundary.Hodge
public import Boundary.LastWall

/-!
# The four moments on the whole domain

Section 6.4. A radial quadratic polynomial constant on the boundary of a
bounded nonempty open set is either constant everywhere or radial about
the centre of a disk equal to that set. The proof uses the last wall
contact of a segment, so it needs no classification of simple closed curves.

The scalar pairing with curl uses the Dirichlet reconstruction and the
Hilbert space duality already available in the bounded-domain library.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
variable {Ω Γ : Set Plane}

def diskAt (Ω : Set Plane) (o : Plane) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Ω = {x | Profile.sq (x-o) < r^2}

/-- The conclusion of the moment criterion for the curl range in the velocity dual. -/
def MomentForm (E : Submodule ℝ (X Ω)) : Prop :=
  ∀ L : X Ω →L[ℝ] ℝ, (∀ v ∈ E, L v = 0) →
    (∃ d : ℝ, ∀ v, L v = d * circulation v) ∨
    (∃ o : Plane, diskAt Ω o ∧ ∃ d e : ℝ, ∀ v, L v = d * circulation v + e * moment o v)

/-- Coordinates in the polynomial space Q of Section 6.1. -/
structure Four where
  constant : ℝ
  first : ℝ
  second : ℝ
  radial : ℝ

def Four.eval (p : Four) (x : Plane) : ℝ :=
  p.constant + p.first*x.1 + p.second*x.2 + p.radial*Profile.sq x

private theorem strict_bound (dom : Domain Ω Γ) (f : Plane → ℝ)
    (hf : Continuous f) (grow : ∀ x ∈ Ω, ∃ y ∈ Ω, f x < f y)
    {C : ℝ} (hc : ∀ x ∈ frontier Ω, f x = C) :
    ∀ x ∈ Ω, f x < C := by
  obtain ⟨p,hp,hm⟩ := dom.bounded.isCompact_closure.exists_isMaxOn
    dom.nonempty.closure hf.continuousOn
  have hwall : p ∈ frontier Ω := by
    refine ⟨hp,fun h => ?_⟩
    obtain ⟨q,hq,hlt⟩ := grow p (interior_subset h)
    exact hlt.not_ge (hm (subset_closure hq))
  intro x hx
  obtain ⟨q,hq,hlt⟩ := grow x hx
  exact (hlt.trans_le (hm (subset_closure hq))).trans_eq (hc p hwall)

private theorem small_shift (ho : IsOpen Ω) {x : Plane} (hx : x ∈ Ω) (w : Plane) :
    ∃ t : ℝ, 0 < t ∧ x + t • w ∈ Ω ∧ x - t • w ∈ Ω := by
  have ha : Continuous (fun t : ℝ => x + t • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hb : Continuous (fun t : ℝ => x - t • w) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), x + t • w ∈ Ω :=
    ha.continuousWithinAt.eventually (ho.eventually_mem (by simpa using hx))
  have hf : ∀ᶠ t in 𝓝[>] (0:ℝ), x - t • w ∈ Ω :=
    hb.continuousWithinAt.eventually (ho.eventually_mem (by simpa using hx))
  obtain ⟨t,⟨hp,hm⟩,ht⟩ := ((he.and hf).and self_mem_nhdsWithin).exists
  exact ⟨t,ht,hp,hm⟩

private theorem radius_grows (ho : IsOpen Ω) (o x : Plane) (hx : x ∈ Ω) :
    ∃ y ∈ Ω, Profile.sq (x-o) < Profile.sq (y-o) := by
  obtain ⟨t,ht,hp,hm⟩ := small_shift ho hx (1,0)
  by_cases h : Profile.sq (x-o) < Profile.sq (x+t • ((1,0) : Plane)-o)
  · exact ⟨_,hp,h⟩
  refine ⟨_,hm,?_⟩
  simp [Profile.sq] at h ⊢
  nlinarith [sq_pos_of_pos ht]

private theorem segment_strict (o x y : Plane) {C t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hx : Profile.sq (x-o) < C) (hy : Profile.sq (y-o) < C) :
    Profile.sq (x + t • (y-x) - o) < C := by
  have h₁ : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hp : 0 ≤ t*(1-t)*Profile.sq (y-x) :=
    mul_nonneg (mul_nonneg ht.1 h₁) (by unfold Profile.sq; positivity)
  have identity : Profile.sq (x + t • (y-x) - o) =
      (1-t)*Profile.sq (x-o) + t*Profile.sq (y-o) - t*(1-t)*Profile.sq (y-x) := by
    simp [Profile.sq]
    ring
  rw [identity]
  rcases ht.1.eq_or_lt with he | he
  · rw [← he]
    simpa using hx
  linarith [mul_le_mul_of_nonneg_left hx.le h₁, mul_lt_mul_of_pos_left hy he]

/-- A nonempty bounded open set with its entire wall on one circle is
the open disk. The strict maximum estimate also excludes radius zero. -/
theorem disk_of_wall_radius (dom : Domain Ω Γ) (o : Plane) {C : ℝ}
    (hc : ∀ x ∈ frontier Ω, Profile.sq (x-o) = C) : diskAt Ω o := by
  have hf : Continuous (fun x : Plane => Profile.sq (x-o)) :=
    ((continuous_fst.sub continuous_const).pow 2).add
      ((continuous_snd.sub continuous_const).pow 2)
  have inside := strict_bound dom _ hf (radius_grows dom.isOpen o) hc
  obtain ⟨y,hy⟩ := dom.nonempty
  have hC : 0 < C := lt_of_le_of_lt (by unfold Profile.sq; positivity) (inside y hy)
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hC,?_⟩
  rw [Real.sq_sqrt hC.le]
  apply Subset.antisymm
  · exact fun x hx => inside x hx
  intro x hx
  let γ := fun t : ℝ => x + t • (y-x)
  have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have endpt : γ 1 ∈ Ω := by simpa [γ] using hy
  have avoid (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∉ frontier Ω :=
    fun hw => (segment_strict o x y ht hx (inside y hy)).ne (hc _ hw)
  have h₀ := avoid 0 (left_mem_Icc.mpr zero_le_one)
  rcases last_wall dom.isOpen zero_lt_one hγ endpt h₀
    (fun t ht h => (avoid t ht h).elim) with hall | ⟨t,ht,hw,_⟩
  · simpa [γ] using hall 0 (left_mem_Icc.mpr zero_le_one)
  · exact (avoid t ht hw).elim

private theorem affine_constant (dom : Domain Ω Γ) (p : Four) (hr : p.radial = 0)
    {C : ℝ} (hc : ∀ x ∈ frontier Ω, p.eval x = C) :
    ∀ x, p.eval x = p.constant := by
  by_cases hz : p.first = 0 ∧ p.second = 0
  · intro x
    simp [Four.eval,hz.1,hz.2,hr]
  have hp : 0 < p.first^2 + p.second^2 := by
    by_cases ha : p.first = 0
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (fun h => hz ⟨ha,h⟩))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
  have hcont : Continuous p.eval := by
    unfold Four.eval Profile.sq
    fun_prop
  have hg (x : Plane) (hx : x ∈ Ω) :
      (∃ y ∈ Ω, p.eval x < p.eval y) ∧ (∃ y ∈ Ω, -p.eval x < -p.eval y) := by
    obtain ⟨t,ht,ha,hb⟩ := small_shift dom.isOpen hx (p.first,p.second)
    refine ⟨⟨_,ha,?_⟩,⟨_,hb,?_⟩⟩ <;> simp [Four.eval,hr] <;> linarith [mul_pos ht hp]
  obtain ⟨x,hx⟩ := dom.nonempty
  have h₁ := strict_bound dom p.eval hcont (fun y hy => (hg y hy).1) hc x hx
  have h₂ := strict_bound dom (fun y => -p.eval y) hcont.neg (fun y hy => (hg y hy).2)
    (C := -C) (fun y hy => congrArg Neg.neg (hc y hy)) x hx
  exact (not_lt.mpr h₁.le (neg_lt_neg_iff.mp h₂)).elim

/-- The level-set step of Section 6.4, including the centre of the disk. -/
theorem classify_wall_polynomial (dom : Domain Ω Γ) (p : Four) {C : ℝ}
    (hc : ∀ x ∈ frontier Ω, p.eval x = C) :
    (∃ d : ℝ, ∀ x, p.eval x = d) ∨
    (∃ o : Plane, diskAt Ω o ∧ ∃ d e : ℝ, ∀ x, p.eval x = d + e * Profile.sq (x-o)) := by
  by_cases hr : p.radial = 0
  · exact Or.inl ⟨_,affine_constant dom p hr hc⟩
  let o : Plane := (-p.first/(2*p.radial),-p.second/(2*p.radial))
  let d := p.constant - p.radial * Profile.sq o
  have he (x : Plane) : p.eval x = d + p.radial * Profile.sq (x-o) := by
    simp [Four.eval,d,o,Profile.sq]
    field_simp
    ring
  have hwall (x : Plane) (hx : x ∈ frontier Ω) : Profile.sq (x-o) = (C-d)/p.radial := by
    apply (eq_div_iff hr).mpr
    linarith [he x,hc x hx]
  exact Or.inr ⟨o,disk_of_wall_radius dom o hwall,d,p.radial,he⟩

/-- Orthogonality of a scalar vorticity to curls of the generated space. -/
def CurlOrthogonal (E : Submodule ℝ (X Ω)) (ψ : Scalar Ω) : Prop :=
  ∀ v ∈ E, ⟪ψ, curl Ω v⟫_ℝ = 0

def pairing (p : Four) (v : X Ω) := ∫ x in Ω, p.eval x * curl Ω v x

/-- The conclusion of the propagation in the polynomial characterization of curl annihilators. -/
def Propagates (E : Submodule ℝ (X Ω)) : Prop :=
  ∀ ψ : Scalar Ω, CurlOrthogonal E ψ →
    ∃ p : Four, ⇑ψ =ᵐ[volume.restrict Ω] p.eval

/-- Scalar Riesz representation after applying the continuous inverse of curl. -/
theorem dual_by_curl (dom : Domain Ω Γ) (L : X Ω →L[ℝ] ℝ) :
    ∃ ψ : Scalar Ω, ∀ v, L v = ⟪ψ,curl Ω v⟫_ℝ := by
  let A := L.comp (reconstruction dom.curl_bijective).toContinuousLinearMap
  refine ⟨(InnerProductSpace.toDual ℝ (Scalar Ω)).symm A,?_⟩
  intro v
  rw [InnerProductSpace.toDual_symm_apply]
  change L v = L (reconstruction dom.curl_bijective (curl Ω v))
  rw [reconstruction_curl]

theorem pairing_eq {ψ : Scalar Ω} {p : Four}
    (ha : ⇑ψ =ᵐ[volume.restrict Ω] p.eval) (v : X Ω) :
    pairing p v = ⟪ψ,curl Ω v⟫_ℝ := by
  rw [pairing,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha] with x hx
  rw [Real.inner_apply,hx,mul_comm]

private theorem radial_pairing (dom : Domain Ω Γ) (p : Four)
    {o : Plane} {d e : ℝ} (hp : ∀ x, p.eval x = d + e * Profile.sq (x-o)) (v : X Ω) :
    pairing p v = d * circulation v + e * moment o v := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr
    ((measure_mono subset_closure).trans_lt dom.bounded.isCompact_closure.measure_lt_top).ne
  let q := fun x : Plane => Profile.sq (x-o)
  have hc : Continuous q :=
    ((continuous_fst.sub continuous_const).pow 2).add
      ((continuous_snd.sub continuous_const).pow 2)
  have hq : MemLp q 2 (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
      (((hc.norm.pow 2).continuousOn.integrableOn_compact
        dom.bounded.isCompact_closure).mono_set subset_closure)
  have h₁ := ((Lp.memLp (curl Ω v)).integrable (by norm_num)).const_mul d
  have h₂ : Integrable (fun x => e * (q x * curl Ω v x)) (volume.restrict Ω) :=
    (hq.integrable_mul (Lp.memLp (curl Ω v))).const_mul e
  have he (x : Plane) : p.eval x * curl Ω v x =
      d * curl Ω v x + e * (q x * curl Ω v x) := by
    rw [hp]
    unfold q
    ring
  unfold pairing
  simp_rw [he]
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul]
  rfl

/-- Combine the polynomial characterization of curl annihilators with the wall condition. The conclusion applies to
all continuous linear functionals on the full H¹ velocity space. -/
theorem moment_form_of_wall (dom : Domain Ω Γ) (E : Submodule ℝ (X Ω))
    (hpol : Propagates E)
    (hwall : ∀ p : Four, (∀ v ∈ E, pairing p v = 0) →
      ∃ C : ℝ, ∀ x ∈ frontier Ω, p.eval x = C) : MomentForm E := by
  intro L hL
  obtain ⟨ψ,hψ⟩ := dual_by_curl dom L
  have hperp : CurlOrthogonal E ψ := fun v hv => (hψ v).symm.trans (hL v hv)
  obtain ⟨p,hp⟩ := hpol ψ hperp
  have he (v : X Ω) : L v = pairing p v := (hψ v).trans (pairing_eq hp v).symm
  obtain ⟨C,hC⟩ := hwall p (fun v hv => (he v).symm.trans (hL v hv))
  rcases classify_wall_polynomial dom p hC with ⟨d,hd⟩ | ⟨o,ho,d,e,hr⟩
  · refine Or.inl ⟨d,?_⟩
    intro v
    rw [he,pairing,circulation]
    simp_rw [hd]
    exact integral_const_mul _ _
  · exact Or.inr ⟨o,ho,d,e,fun v => (he v).trans (radial_pairing dom p hr v)⟩

end Planar.Interior
