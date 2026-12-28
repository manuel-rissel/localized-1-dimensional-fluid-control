module
public import Boundary.Potential
public import Boundary.Wall

/-!
# A smooth defining function with inward unit gradient

The sign of a defining function determines its normalized gradient on the
wall. After normalization the local defining functions can be combined
with smooth cutoffs without altering their first derivatives on the wall.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Set Spatial Metric Filter
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Chart Ω Γ}

structure WallDepth (c : Chart Ω Γ) where
  depth : Plane → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) depth
  compact : HasCompactSupport depth
  region : ∀ z, z ∈ Ω ↔ 0 < depth z
  wall : ∀ y ∈ Ioo (0:ℝ) 5, depth (c.ξ y) = 0
  normal : ∀ y ∈ Ioo (0:ℝ) 5, gradient depth (c.ξ y) = -c.n y

namespace WallDepth

private theorem directional {ρ : Plane → ℝ} {z : Plane} (hρ : ContDiff ℝ ∞ ρ)
    (h₀ : ρ z = 0) (v : Plane) (hv : fderiv ℝ ρ z v < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ρ (z + t • v) < 0 := by
  have hp : HasDerivAt (fun s : ℝ ↦ z + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have hd := (hρ.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  filter_upwards [hd.tendsto_slope_zero_right.eventually (eventually_lt_nhds hv),
    self_mem_nhdsWithin] with t ht ht'
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, h₀, sub_zero,
    smul_eq_mul] at ht
  exact neg_of_mul_neg_right ht (inv_nonneg.mpr (le_of_lt (show 0 < t from ht')))

private theorem unit_sign {ρ : Plane → ℝ} {z : Plane} {v : Vec}
    (hv : ⟪‖gradient ρ z‖⁻¹ • gradient ρ z,v⟫_ℝ < 0) :
    fderiv ℝ ρ z (v 0,v 1) < 0 := by
  rw [real_inner_smul_left] at hv
  have h := neg_of_mul_neg_right hv (inv_nonneg.mpr (norm_nonneg _))
  rw [← PotentialData.deriv_pair]
  simpa [PiLp.inner_apply,Fin.sum_univ_two,Transit.dot,mul_comm] using h

/-- Two outward unit normals from local defining functions agree. Otherwise
their difference points strictly inwards for one and outwards for the other. -/
private theorem outward {ρ σ : Plane → ℝ} {z : Plane} (hρ : ContDiff ℝ ∞ ρ)
    (hσ : ContDiff ℝ ∞ σ) (h₁ : ρ z = 0) (h₂ : σ z = 0)
    (hn : gradient ρ z ≠ 0) (hm : gradient σ z ≠ 0)
    (h : ∀ᶠ x in 𝓝 z, ρ x < 0 ↔ σ x < 0) :
    ‖gradient ρ z‖⁻¹ • gradient ρ z = ‖gradient σ z‖⁻¹ • gradient σ z := by
  let u := ‖gradient ρ z‖⁻¹ • gradient ρ z
  let v := ‖gradient σ z‖⁻¹ • gradient σ z
  have hu : ‖u‖ = 1 := by
    rw [show u = _ from rfl, norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have hv : ‖v‖ = 1 := by
    rw [show v = _ from rfl, norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]
  change u = v
  by_contra hn'
  have hpos := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn'))
  rw [norm_sub_sq_real,hu,hv] at hpos
  have hd : ⟪u,v-u⟫_ℝ < 0 := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,hu]
    linarith
  have hd' : ⟪v,u-v⟫_ℝ < 0 := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,hv,real_inner_comm]
    linarith
  let w : Plane := ((v-u) 0, (v-u) 1)
  have hw : fderiv ℝ ρ z w < 0 := unit_sign hd
  have hw' : fderiv ℝ σ z w > 0 := by
    have hq := unit_sign (ρ := σ) (z := z) hd'
    rw [show ((u-v) 0,(u-v) 1) = -w by rw [← neg_sub v u]; rfl,map_neg] at hq
    exact neg_lt_zero.mp hq
  have hp : HasDerivAt (fun s : ℝ ↦ z + s • w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z
  have hlim : Tendsto (fun s : ℝ ↦ z + s • w) (𝓝[>] 0) (𝓝 z) := by
    simpa using hp.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hneg := directional hρ h₁ w hw
  have hpos' := directional (z := z) hσ.neg (by simp [h₂]) w (by simp [hw'])
  obtain ⟨t,ht,ht',ht''⟩ := ((hlim.eventually h).and (hneg.and hpos')).exists
  exact (neg_neg_iff_pos.mp ht'').not_ge (ht.mp ht').le


/-- A potential can be multiplied by a factor at any of its zeros
without differentiating the factor in the resulting gradient. -/
private theorem mul_grad {a f : Plane → ℝ} {x : Plane} (ha : DifferentiableAt ℝ a x)
    (hf : DifferentiableAt ℝ f x) (hz : f x = 0) :
    gradient (fun z => a z * f z) x = a x • gradient f x := by
  rw [show (fun z => a z * f z) = a * f from rfl]
  change gradMap (fderiv ℝ (a * f) x) = a x • gradMap (fderiv ℝ f x)
  rw [fderiv_mul ha hf,hz]
  simp


/-- The normalized outward direction depends only on the point of the wall. -/
def wallNormal (dom : Domain Ω Γ) (z : Plane) : Vec := by
  classical
  exact if hz : z ∈ frontier Ω then
    let ρ := Classical.choose (dom.smooth z hz)
    ‖gradient ρ z‖⁻¹ • gradient ρ z
  else 0

private theorem normal_exists (dom : Domain Ω Γ) (z : Plane) (hz : z ∈ frontier Ω) :
    ∃ ρ : Plane → ℝ, ContDiff ℝ ∞ ρ ∧ ρ z = 0 ∧ gradient ρ z ≠ 0 ∧
      (∀ᶠ x in 𝓝 z, x ∈ Ω ↔ ρ x < 0) ∧
      wallNormal dom z = ‖gradient ρ z‖⁻¹ • gradient ρ z := by
  have H := (dom.smooth z hz).choose_spec
  exact ⟨_, H.1, H.2.1, H.2.2.1, H.2.2.2, by rw [wallNormal, dite_eq_left hz]⟩

theorem wallNormal_eq (dom : Domain Ω Γ) {z : Plane} (hz : z ∈ frontier Ω)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ ∞ ρ) (h₀ : ρ z = 0) (hn : gradient ρ z ≠ 0)
    (hw : ∀ᶠ x in 𝓝 z, x ∈ Ω ↔ ρ x < 0) :
    wallNormal dom z = ‖gradient ρ z‖⁻¹ • gradient ρ z := by
  obtain ⟨σ,hσ,hz',hn',hw',h⟩ := normal_exists dom z hz
  exact h.trans (outward hσ hρ hz' h₀ hn' hn
    ((hw'.and hw).mono fun _ hp => hp.1.symm.trans hp.2))

/-- A local defining function normalized along the wall. -/
private theorem local_depth (c : Domain Ω Γ) (x : Plane)
    (hx : x ∈ closure Ω) :
    ∃ f : Plane → ℝ, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z ∧ (z ∈ Ω ↔ 0 < f z) ∧
      ∀ y ∈ frontier Ω, z = y → f z = 0 ∧ gradient f z = -(wallNormal c y) := by
  by_cases hi : x ∈ Ω
  · refine ⟨fun _ => 1, ?_⟩
    filter_upwards [c.isOpen.eventually_mem hi] with z hz
    refine ⟨contDiffAt_const,iff_of_true hz zero_lt_one,?_⟩
    intro y hy he
    exact (hy.2 (by rw [c.isOpen.interior_eq,← he]; exact hz)).elim
  have hwall : x ∈ frontier Ω := ⟨hx, by rwa [c.isOpen.interior_eq]⟩
  obtain ⟨ρ,hρ,_,hn,hΩ⟩ := c.smooth x hwall
  let a : Plane → ℝ := fun z => -‖gradient ρ z‖⁻¹
  refine ⟨fun z => a z * ρ z,?_⟩
  filter_upwards [hΩ.eventually_nhds,
    (smooth_gradient hρ).continuous.continuousAt.eventually_ne hn] with z hz hnz
  have ha : ContDiffAt ℝ ∞ a z :=
    ((((smooth_gradient hρ).contDiffAt.norm ℝ hnz).inv (norm_ne_zero_iff.mpr hnz))).neg
  have ha' : a z < 0 := neg_neg_of_pos (inv_pos.mpr (norm_pos_iff.mpr hnz))
  refine ⟨ha.mul hρ.contDiffAt,?_,?_⟩
  · rw [hz.self_of_nhds]
    exact ⟨mul_pos_of_neg_of_neg ha', fun h => neg_of_mul_pos_right h ha'.le⟩
  intro y hy he
  subst z
  have hz' : ρ y = 0 := Chart.defining_zero hρ.continuous hy hz
  obtain ⟨σ,hσ,h₀,hm,hσΩ,hσn⟩ := normal_exists c y hy
  have he := outward hρ hσ hz' h₀ hnz hm
    ((hz.and hσΩ).mono fun _ h => h.1.symm.trans h.2)
  refine ⟨by rw [hz', mul_zero],?_⟩
  rw [mul_grad (ha.differentiableAt (by simp)) (hρ.differentiable (by simp) _) hz',hσn,← he]
  exact neg_smul _ _

/-- An interpolated depth and its weight. The derivative on the wall is
scaled by the same weight, which will eventually equal one. -/
private structure Piece (c : Domain Ω Γ) where
  w : Plane → ℝ
  d : Plane → ℝ
  ws : ContDiff ℝ ∞ w
  ds : ContDiff ℝ ∞ d
  comp : HasCompactSupport d
  range : ∀ z, w z ∈ Icc (0:ℝ) 1
  inside : ∀ z ∈ Ω, 0 ≤ d z ∧ (w z = 1 → 0 < d z)
  outside : ∀ z ∉ Ω, d z ≤ 0
  wall : ∀ y ∈ frontier Ω, d y = 0
  grad : ∀ y ∈ frontier Ω, gradient d y = w y • (-(wallNormal c y))

private def Piece.zero (c : Domain Ω Γ) : Piece c where
  w := fun _ => 0
  d := fun _ => 0
  ws := contDiff_const
  ds := contDiff_const
  comp := hasCompactSupport_iff_eventuallyEq.mpr (EventuallyEq.refl _ _)
  range := fun _ => ⟨le_rfl,zero_le_one⟩
  inside := fun _ _ => ⟨le_rfl,fun h => (zero_ne_one h).elim⟩
  outside := fun _ _ => le_rfl
  wall := fun _ _ => rfl
  grad := fun _ _ => by simp [Spatial.gradient]

private theorem local_piece (c : Domain Ω Γ) (x : Plane)
    (hx : x ∈ closure Ω) : ∃ p : Piece c, ∀ᶠ z in 𝓝 x, p.w z = 1 := by
  obtain ⟨f,hf⟩ := local_depth c x hx
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hf
  let χ : ContDiffBump x := ⟨r/2/2,r/2,half_pos (half_pos hr),half_lt_self (half_pos hr)⟩
  have hin {z : Plane} (hz : z ∈ Function.support χ) : z ∈ ball x r := by
    rw [χ.support_eq] at hz
    exact ball_subset_ball (half_lt_self hr).le hz
  have hlocal (z : Plane) (hz : z ∉ tsupport χ) :
      (fun u => χ u * f u) =ᶠ[𝓝 z] (fun _ => (0:ℝ)) := by
    filter_upwards [isClosed_tsupport (χ : Plane → ℝ) |>.isOpen_compl |>.eventually_mem hz]
      with u hu
    rw [show χ u = 0 from Function.notMem_support.mp (fun h => hu (subset_tsupport χ h)), zero_mul]
  refine ⟨⟨χ, fun z => χ z * f z, χ.contDiff, ?_, χ.hasCompactSupport.mul_right,
    fun _ => ⟨χ.nonneg, χ.le_one⟩,?_,?_,?_,?_⟩,χ.eventuallyEq_one⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport χ
    · have hz' : z ∈ ball x r := by
        rw [χ.tsupport_eq] at hz
        exact closedBall_subset_ball (half_lt_self hr) hz
      exact χ.contDiffAt.mul (hb hz').1
    · exact contDiffAt_const.congr_of_eventuallyEq (hlocal z hz)
  · intro z hz
    by_cases he : χ z = 0
    · simp [he]
    have hp := (hb (hin he)).2.1.mp hz
    exact ⟨mul_nonneg χ.nonneg hp.le,fun h => by rwa [h,one_mul]⟩
  · intro z hz
    by_cases he : χ z = 0
    · simp [he]
    exact mul_nonpos_of_nonneg_of_nonpos χ.nonneg
      (le_of_not_gt (mt (hb (hin he)).2.1.mpr hz))
  · intro y hy
    by_cases he : χ y = 0
    · rw [he,zero_mul]
    rw [((hb (hin he)).2.2 y hy rfl).1,mul_zero]
  · intro y hy
    by_cases he : y ∈ tsupport χ
    · have hz : y ∈ ball x r := by
        rw [χ.tsupport_eq] at he
        exact closedBall_subset_ball (half_lt_self hr) he
      obtain ⟨ha,_,ha'⟩ := hb hz
      obtain ⟨hz',hg⟩ := ha' y hy rfl
      rw [mul_grad ((χ.contDiff (n := ⊤)).differentiable (by simp) _)
        (ha.differentiableAt (by simp)) hz',hg]
    · rw [show χ y = 0 from Function.notMem_support.mp (fun h => he (subset_tsupport χ h)),zero_smul]
      simp [Spatial.gradient,(hlocal _ he).fderiv_eq (𝕜 := ℝ)]

private theorem add_grad {f g : Plane → ℝ} {x : Plane} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun z => f z + g z) x = gradient f x + gradient g x := by
  change gradMap (fderiv ℝ (f + g) x) = gradMap (fderiv ℝ f x) + gradMap (fderiv ℝ g x)
  rw [fderiv_add hf hg, map_add]

/-- Add the second local potential with the weight still available after
the first one. This preserves the sign throughout the plane. -/
private def Piece.combine {c : Domain Ω Γ} (p q : Piece c) : Piece c where
  w := fun z => p.w z + (1-p.w z)*q.w z
  d := fun z => p.d z + (1-p.w z)*q.d z
  ws := p.ws.add ((contDiff_const.sub p.ws).mul q.ws)
  ds := p.ds.add ((contDiff_const.sub p.ws).mul q.ds)
  comp := p.comp.add q.comp.mul_left
  range := by
    intro z
    have h := sub_nonneg.mpr (p.range z).2
    exact ⟨add_nonneg (p.range z).1 (mul_nonneg h (q.range z).1),
      by linarith [mul_le_of_le_one_right h (q.range z).2]⟩
  inside := by
    intro z hz
    obtain ⟨ha,hb⟩ := p.inside z hz
    obtain ⟨hc,hd⟩ := q.inside z hz
    refine ⟨add_nonneg ha (mul_nonneg (sub_nonneg.mpr (p.range z).2) hc),?_⟩
    intro he
    rcases (p.range z).2.eq_or_lt with h|h
    · rw [h,sub_self,zero_mul,add_zero]
      exact hb h
    have h' := sub_pos.mpr h
    have he' : q.w z = 1 := by
      apply mul_left_cancel₀ h'.ne'
      linarith
    exact add_pos_of_nonneg_of_pos ha (mul_pos h' (hd he'))
  outside := fun z hz => add_nonpos (p.outside z hz)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (p.range z).2) (q.outside z hz))
  wall := fun y hy => by rw [p.wall y hy,q.wall y hy,mul_zero,add_zero]
  grad := by
    intro y hy
    have ha : DifferentiableAt ℝ (fun z => 1-p.w z) y :=
      (differentiableAt_const _).sub (p.ws.differentiable (by simp) _)
    have hq := q.ds.differentiable (by simp) y
    rw [add_grad (g := fun z => (1-p.w z)*q.d z) (p.ds.differentiable (by simp) _) (ha.mul hq),
      mul_grad ha hq (q.wall y hy),p.grad y hy,q.grad y hy,add_smul,mul_smul]

private theorem piece (c : Domain Ω Γ) :
    ∃ p : Piece c, ∀ x ∈ closure Ω, p.w x = 1 := by
  apply c.bounded.isCompact_closure.induction_on (p := fun s =>
    ∃ p : Piece c, ∀ x ∈ s, p.w x = 1)
  · exact ⟨Piece.zero c,by simp⟩
  · rintro s t h ⟨p,hp⟩
    exact ⟨p,fun x hx => hp x (h hx)⟩
  · rintro s t ⟨p,hp⟩ ⟨q,hq⟩
    refine ⟨p.combine q,?_⟩
    intro z hz
    change p.w z + (1-p.w z)*q.w z = 1
    rcases hz with h|h
    · rw [hp z h,sub_self,zero_mul,add_zero]
    · rw [hq z h,mul_one,add_sub_cancel]
  · intro x hx
    obtain ⟨p,hp⟩ := local_piece c x hx
    exact ⟨{z | p.w z = 1},mem_nhdsWithin_of_mem_nhds hp,p,fun _ h => h⟩

end WallDepth

/-- A single defining function realizes arclength-normalized outward
gradients simultaneously at every point, including both prescribed arcs. -/
theorem Domain.wall_function (dom : Domain Ω Γ) :
    ∃ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ z, z ∈ Ω ↔ ψ z < 0) ∧
      ∀ z ∈ frontier Ω, ψ z = 0 ∧ gradient ψ z = WallDepth.wallNormal dom z := by
  obtain ⟨p,hp⟩ := WallDepth.piece dom
  refine ⟨-p.d,p.ds.neg,p.comp.neg,?_,?_⟩
  · intro z
    simp only [Pi.neg_apply, neg_lt_zero]
    exact ⟨fun hz => (p.inside z hz).2 (hp z (subset_closure hz)),
      fun h => Classical.byContradiction fun hz => h.not_ge (p.outside z hz)⟩
  · intro y hy
    refine ⟨by simp [p.wall y hy],?_⟩
    have hgrad := p.grad y hy
    rw [hp _ hy.1,one_smul] at hgrad
    rw [← neg_eq_iff_eq_neg.mpr hgrad]
    simp [Spatial.gradient, fderiv_neg, add_comm]

theorem Domain.wall_depth (dom : Domain Ω Γ) (c : Chart Ω Γ) : Nonempty (WallDepth c) := by
  obtain ⟨p,hp⟩ := WallDepth.piece dom
  refine ⟨⟨p.d,p.ds,p.comp,?_,fun _ hy => p.wall _ (c.wall (c.image hy)),?_⟩⟩
  · intro z
    exact ⟨fun hz => (p.inside z hz).2 (hp z (subset_closure hz)),
      fun h => Classical.byContradiction fun hz => h.not_ge (p.outside z hz)⟩
  · intro y hy
    have h := c.wall (c.image hy)
    obtain ⟨ρ,hs,hzero,hn,hw,he⟩ := c.normal _ hy
    rw [p.grad _ h,hp _ h.1,one_smul,WallDepth.wallNormal_eq dom h hs hzero hn hw,he]

end LocalizedBoundary
