module
public import ControlData
public import Planar.WallData.Curl
public import SingleControl.HeightTopologyDensity
public import SingleControl.IndicatorLaw
public import SingleControl.RegionMeans
public import SingleControl.Theorems.FourierCriterion
public import SingleControl.Theorems.Headline
public import SingleControl.Theorems.RangeBounded
public import SingleControl.Theorems.RangeTorus

/-!
# A single scalar control for planar Navier–Stokes flows

In a bounded domain we specify the velocity and curl by weak derivatives and the
two traces by Green identities. The same velocity satisfies momentum with a
distributional pressure. The control may be confined to any final window (b,T).
The exact observations and the norm estimate concern the same terminal field. Scalar and vector fields are L² equivalence classes.
The space called H in the paper is Solenoidal Ω. The first entry of a jet
is its value. Its other entries are its two weak partial derivatives.
The inlet density f is denoted by p.u and the outlet density g by p.v.
-/

@[expose] public noncomputable section
namespace PlanarControl.Bounded
open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace Real Distributions

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {k : ℕ}
variable {ω₀ : Set Plane} {a : ℝ} {z : Plane}

open SingleControl

private theorem SmoothDomain.original (d : SmoothDomain Ω) : Interior.SmoothDomain Ω :=
  ⟨d.isOpen,d.bounded,d.nonempty,d.simplyConnected,d.smooth⟩

private theorem SmoothDomain.access (d : SmoothDomain Ω) (h : Accessible Ω Γ) :
    LocalizedBoundary.Domain Ω Γ :=
  ⟨d.isOpen,d.bounded,d.nonempty,d.simplyConnected,d.smooth,h.1,h.2⟩

private def Arcs.original (a : Arcs Ω Γ) : Planar.ArcControl.Arcs Ω Γ :=
  ⟨a.L,a.d,a.e,a.pos,a.gap,a.length_pos,a.ξ,a.n,a.smooth,a.regular,a.inj,a.wall,a.oriented,a.normal⟩

private def Arcs.ofOriginal (a : Planar.ArcControl.Arcs Ω Γ) : Arcs Ω Γ :=
  ⟨a.L,a.d,a.e,a.pos,a.gap,a.length_pos,a.ξ,a.n,a.smooth,a.regular,a.inj,a.wall,a.oriented,a.normal⟩

private def Densities.original (p : Densities c) : Planar.ArcControl.Densities c.original :=
  ⟨p.u,p.v,p.smooth_u,p.smooth_v,p.in_pos,p.in_off,p.out_pos,p.out_off,p.mass_u,p.mass_v⟩

variable {ν T b ε ζ : ℝ} {F : ℝ → L2 Ω} {α φ : ℝ → ℝ} {p : Densities c}

private def Flow.motion (u : Flow ν T F (wall p φ α)) : Wall.Motion p.original φ ν T F α :=
  ⟨u.U,u.u,u.vort,u.Dvort,u.continuous,u.energy,u.value,u.curl,u.curl_continuous,u.curl_energy,
    u.momentum,u.normal,u.vorticity⟩

private def Flow.ofMotion (m : Wall.Motion p.original φ ν T F α) : Flow ν T F (wall p φ α) :=
  ⟨m.U,m.u,m.vort,m.Dvort,m.continuous,m.energy,m.value,m.curl,m.curl_continuous,m.curl_energy,
    m.momentum,m.normal,m.vorticity⟩

private def Flow.interior (u : Flow ν T F closedWall) :
    Planar.Interior.InteriorFlow Ω ν T F :=
  ⟨u.U,u.u,u.vort,u.Dvort,u.continuous,u.energy,u.value,u.curl,u.curl_continuous,u.curl_energy,
    u.momentum,fun t ht => (LocalizedBoundary.Spatial.mem_solenoidal_iff Ω _).mpr (u.normal t ht),
    u.vorticity⟩

private def Flow.ofInterior (m : Planar.Interior.InteriorFlow Ω ν T F) : Flow ν T F closedWall :=
  ⟨m.U,m.u,m.ω,m.Dω,m.continuous,m.energy,m.value,m.curl,m.curl_continuous,m.curl_energy,
    m.momentum,fun t ht => (LocalizedBoundary.Spatial.mem_solenoidal_iff Ω _).mp (m.tangent t ht),
    m.wall⟩

private theorem profile_field (ha : 0 < a) (hω : disk z a ⊆ ω₀) :
    Profile ω₀ a z (Interior.field Ω ha z) := by
  have he : formula a z = Planar.Profile.W a z := Interior.formula_eq ha z
  exact ⟨he.symm ▸ Planar.Profile.smooth ha z,he.symm ▸ Planar.Profile.compact ha z,
    he.symm ▸ Planar.Profile.localized ha (fun _ h => hω h.le),
    he.symm ▸ Planar.Profile.solenoidal ha z,he.symm ▸ Planar.Profile.nonzero ha z,
    Interior.field_indicator_ae Ω ha hω⟩

variable {x : L2 Ω} {v : V Ω} {U : Set (V Ω)} {G : V Ω → EuclideanSpace ℝ (Fin k)}

private theorem Observation.reduce (h : Observation v U G) (hk : 1 ≤ k)
    (d : SmoothDomain Ω) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ g : V Ω → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 1 g U ∧ Function.Surjective (fderiv ℝ g v) ∧
        ∀ y, g y = g v → G y = G v := by
  rcases h.2 with hG | ⟨L,rfl⟩
  · exact ⟨k,hk,G,hG.1,hG.2,fun _ h => h⟩
  · obtain ⟨n,hn,g,hg,hs,he⟩ := Theorems.RangeReduction.bounded_test d.original.wall v L
    exact ⟨n,hn,g,hg.contDiffOn,hs,he⟩

private theorem interior_unique (d : SmoothDomain Ω) (hν : 0 < ν)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) (u w : Flow ν T F closedWall)
    (h : u.U 0 = w.U 0) : EqOn u.U w.U (Icc 0 T) := by
  obtain ⟨a⟩ := Wall.choose_arcs d.original.wall
  let q := Wall.standardDensities a
  exact (Theorems.homogeneous q u.interior).unique (Theorems.homogeneous q w.interior)
    d.original.wall hν hf h

private theorem interior_goal (d : SmoothDomain Ω) (hsub : ω₀ ⊆ Ω)
    (ha : 0 < a) (hω : disk z a ⊆ ω₀) (hν : 0 < ν) (hb : 0 ≤ b) (ht : b < T)
    (hε : 0 < ε) (hx : x ∈ Solenoidal Ω) (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (hk : 1 ≤ k) (h : Observation v U G) :
    InteriorGoal (Interior.field Ω ha z) ν T b ε x F v U G := by
  obtain ⟨n,_,g,hg,hs,he⟩ := h.reduce hk d
  have hx' := (Interior.orthogonal_iff d.original x).mpr hx
  obtain ⟨α,hα,hc,hw,y,hy,hu,hd,hm⟩ :=
    Theorems.theorem_2_1 d.original hsub ha hω hν hb ht hε hx' hF g v h.1 hg hs
  have hf := Theorems.load_memLp hα.continuous (Interior.field Ω ha z) hF
  obtain ⟨u,hi,hT,hp,_⟩ := Theorems.interior_physical d.original hf hy
  exact ⟨α,⟨hα,hc,hw⟩,Flow.ofInterior u,y,hi,hT,hp,
    fun w h₀ => interior_unique d hν hf _ w (hi.trans h₀.symm),hu,hd,he y hm⟩

private theorem steers_of_matching (d : SmoothDomain Ω) (hΓ : Accessible Ω Γ)
    (m : Theorems.WallMatching p.original φ) : Steers p φ := by
  intro ν T b ε ζ hν hb ht hε hζ x hx F hF k hk v U G h
  obtain ⟨n,hn,g,hg,hs,he⟩ := h.reduce hk d
  obtain ⟨α,u,y,hα,hc,hw,hz,hp,hi,hT,hu,hd,hm⟩ :=
    m ν T b ε ζ hν hb ht hε hζ x hx F hF n hn g v U h.1 hg hs
  have dom := d.access hΓ
  exact ⟨α,⟨hα,hc,hw⟩,⟨hz,hp⟩,(Theorems.volumes p.original (Theorems.admissible_of_sup hα hc hw hz hp)).2,
    Flow.ofMotion u,y,hi,hT,Pressure.motion_momentum dom u hF,
    fun w h₀ => u.unique w.motion dom hν hF (hi.trans h₀.symm),hu,hd,he y hm⟩

/-- Theorem 2.1. Any admissible disk determines a fixed three-vortex profile.
For every space-time force, control is possible in any final time window. -/
theorem interior_control (d : SmoothDomain Ω) (hsub : ω₀ ⊆ Ω)
    (ha : 0 < a) (hω : disk z a ⊆ ω₀) :
    ∃ W : L2 Ω, Profile ω₀ a z W ∧
    ∀ ν T b ε : ℝ, 0 < ν → 0 ≤ b → b < T → 0 < ε →
    ∀ x ∈ Solenoidal Ω, ∀ B : ℝ × Plane → Vec,
    MemLp B 2 (volume.restrict (Ioo 0 T ×ˢ Ω)) →
    ∃ F : ℝ → L2 Ω, Slices T B F ∧
    ∀ k : ℕ, 1 ≤ k → ∀ (v : V Ω) (U : Set (V Ω)) (G : V Ω → EuclideanSpace ℝ (Fin k)),
    Observation v U G → InteriorGoal W ν T b ε x F v U G := by
  refine ⟨Interior.field Ω ha z,profile_field ha hω,?_⟩
  intro ν T b ε hν hb ht hε x hx B hB
  obtain ⟨F,hF,hr,he⟩ := ForceFubini.of_cylinder hB
  exact ⟨F,⟨hF,hr,he⟩,fun _ hk _ _ _ h =>
    interior_goal d hsub ha hω hν hb ht hε hx hF hk h⟩

/-- Theorem 2.2. For every allowed pair of unit-mass densities, take the
normal profile g−f and the inlet curl profile f. The volume transported
across either arc returns to zero and stays smaller than ζ in magnitude. -/
theorem boundary_control (d : SmoothDomain Ω) (hΓ : Accessible Ω Γ) (p : Densities c) :
    Steers p p.u := by
  exact steers_of_matching d hΓ (Theorems.theorem_2_2 Ω Γ (d.access hΓ) c.original p.original)

/-- Main theorem. Every open control region admits a fixed interior profile
and every accessible boundary portion admits a pair of arcs. For any such
arcs and densities, both laws work for the very same force, data, target and
observations. The coefficients are chosen separately. Set b = 0 for (0,T). -/
theorem localized_control (d : SmoothDomain Ω) (hΓ : Accessible Ω Γ)
    (ho : IsOpen ω₀) (hn : ω₀.Nonempty) (hsub : ω₀ ⊆ Ω) :
    (∃ c : Arcs Ω Γ, Nonempty (Densities c)) ∧
    ∃ (z : Plane) (a : ℝ) (W : L2 Ω), 0 < a ∧ disk z a ⊆ ω₀ ∧ Profile ω₀ a z W ∧
    ∀ (c : Arcs Ω Γ) (p : Densities c), ∀ ν T b ε ζ : ℝ,
    0 < ν → 0 ≤ b → b < T → 0 < ε → 0 < ζ →
    ∀ x ∈ Solenoidal Ω, ∀ B : ℝ × Plane → Vec,
    MemLp B 2 (volume.restrict (Ioo 0 T ×ˢ Ω)) →
    ∃ F : ℝ → L2 Ω, Slices T B F ∧
    ∀ k : ℕ, 1 ≤ k → ∀ (v : V Ω) (U : Set (V Ω)) (G : V Ω → EuclideanSpace ℝ (Fin k)),
    Observation v U G → InteriorGoal W ν T b ε x F v U G ∧
      BoundaryGoal p p.u ν T b ε ζ x F v U G := by
  obtain ⟨a₀⟩ := Wall.choose_arcs (d.access hΓ)
  let p₀ := Wall.standardDensities a₀
  obtain ⟨z,a,ha,hω⟩ := Interior.choose_scale ho hn
  obtain ⟨W,hW,h⟩ := interior_control d hsub ha hω
  refine ⟨⟨Arcs.ofOriginal a₀,⟨⟨p₀.u,p₀.v,p₀.smooth_u,p₀.smooth_v,p₀.in_pos,p₀.in_off,
    p₀.out_pos,p₀.out_off,p₀.mass_u,p₀.mass_v⟩⟩⟩,z,a,W,ha,hω,hW,?_⟩
  intro c p ν T b ε ζ hν hb ht hε hζ x hx B hB
  obtain ⟨F,hF,hint⟩ := h ν T b ε hν hb ht hε x hx B hB
  refine ⟨F,hF,?_⟩
  intro k hk v U G hG
  exact ⟨hint k hk v U G hG,
    boundary_control d hΓ p ν T b ε ζ hν hb ht hε hζ x hx F hF.1 k hk v U G hG⟩

/-- Lemma 3.1 on the bounded tangent space. Curl is an isomorphism and
the velocities reconstructed from smooth interior tests are dense in H¹. -/
theorem curl_inversion (d : SmoothDomain Ω) :
    ∃ K : Scalar Ω ≃L[ℝ] V Ω,
      (∀ w v, CurlOf v w ↔ v = K w) ∧
      Dense {v : V Ω | ∃ w : Scalar Ω, v = K w ∧ ∃ f : Plane → ℝ,
        ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
          f =ᵐ[volume.restrict Ω] ⇑w} := by
  obtain ⟨K,hw,hv,hd,_⟩ := Planar.WallData.lemma_3_1_tangent d.original.wall
  refine ⟨K,fun w v => ?_,hd.mono ?_⟩
  · rw [show CurlOf v w ↔ LocalizedBoundary.Spatial.curl Ω v = w from
      LocalizedBoundary.Spatial.curl_agrees _ _]
    exact ⟨fun h => (hv v).symm.trans (congrArg K h),fun h => h.symm ▸ hw w⟩
  · rintro _ ⟨f,rfl⟩
    exact ⟨f.val,rfl,(LocalizedBoundary.mem_testSpace_iff f.val).mp f.property⟩

private theorem matching_of_steers (h : Steers p φ) : Theorems.WallMatching p.original φ := by
  intro ν T b ε ζ hν hb ht hε hζ x hx F hF k hk G v U hU hG hs
  obtain ⟨α,⟨hα,hc,hw⟩,⟨hz,hp⟩,_,u,y,hi,hT,_,_,hy⟩ :=
    h ν T b ε ζ hν hb ht hε hζ x hx F hF k hk v U G ⟨hU,Or.inl ⟨hG,hs⟩⟩
  exact ⟨α,u.motion,y,hα,hc,hw,hz,hp,hi,hT,hy⟩

private theorem uniform_of_original (h : Theorems.Uniform p.original φ) : Uniform p φ := by
  intro ν T b ε ζ hν hb ht hε hζ R hR A hA hAc B hB hBc
  obtain ⟨α,ha,γ,hγ,hu⟩ := h ν T b ε ζ hν hb ht hε hζ R hR A hA hAc B hB hBc
  refine ⟨α,⟨fun v => ?_,ha.common,ha.joint⟩,γ,hγ,?_⟩
  · have hv := ha.valid v
    exact ⟨⟨hv.smooth,hv.compact,hv.support⟩,hv.zero,hv.sup_lt (hb.trans ht.le)⟩
  · intro x hx hR f hf F hF v
    obtain ⟨y,⟨u,hi,hT⟩,hd⟩ := hu x hx hR f hf F hF v
    exact ⟨Flow.ofMotion u,y,hi,hT,hd⟩

private theorem rest_iff (dom : LocalizedBoundary.Domain Ω Γ) :
    FromRest p φ ↔ Reflection.FromRest dom p.original φ := by
  have hcurl (v : V Ω) := LocalizedBoundary.Spatial.curlJet_ae Ω v.val
  constructor
  · rintro ⟨ν,T,hν,hT,α,u,z,⟨ha,hc,hs⟩,hz,hi,hw,hne⟩
    have he : z = Wall.KOne dom := by
      apply dom.curl_bijective.injective
      apply Lp.ext
      filter_upwards [hcurl z,hw,Wall.curl_KOne dom] with x h f g
      exact h.trans (f.trans g.symm)
    subst z
    exact ⟨ν,T,hν,hT,α,u.motion,ha,hc,hs,hz,hi,hne⟩
  · rintro ⟨ν,T,hν,hT,α,u,ha,hc,hs,hz,hi,hne⟩
    refine ⟨ν,T,hν,hT,α,Flow.ofMotion u,Wall.KOne dom,⟨ha,hc,hs⟩,hz,hi,?_,hne⟩
    filter_upwards [hcurl (Wall.KOne dom),Wall.curl_KOne dom] with x h g
    exact h.symm.trans g

namespace Saturation
open LocalizedBoundary (Domain VelocityInterpolation velocityRHS velocityRHS_apply convectionForm)
open LocalizedBoundary.Spatial (val turnField_ae)
open SingleControl.Cone.Rough (time Load ProfileLift traceMap tangent trace_unique trace_normal
  wallSignal wallSignal_ae wallSignal_trace wallMap wallMap_ae dualInput dual_eval
  insertion_eq rhs source body body_eq interval_congr Transported Multiplies)
variable {Y : L2 Ω} {K : ℝ} {Z : ℝ → L2 Ω}
    {L : ℝ → Scalar Ω →L[ℝ] L2 Ω} {B : Cone.Rough.V Ω T →L[ℝ] Load Ω T}

private theorem harmonic_iff : Harmonic p Y ↔ ProfileLift p.original Y :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.smooth,h.curl,h.normal⟩⟩

private theorem family_iff {K : Type} [TopologicalSpace K] {A : K → ℝ → ℝ} :
    Family T A ↔ ∃ J, Cone.Background T T J A := by
  constructor
  · rintro ⟨ha,⟨J,hJ,hj,hs⟩,hc⟩
    refine ⟨J,fun i => ⟨(ha i).1,(ha i).2.1,?_⟩,hJ,?_,hs,hc⟩
    · simpa only [sub_self] using (ha i).2.2
    · simpa only [sub_self] using hj
  · rintro ⟨J,h⟩
    refine ⟨fun i => ⟨(h.valid i).smooth,(h.valid i).compact,?_⟩,
      ⟨J,h.compact,?_,h.common⟩,h.joint⟩
    · simpa only [sub_self] using (h.valid i).support
    · simpa only [sub_self] using h.inner

private theorem convection_eq (l : VelocityInterpolation Ω K) (w z : V Ω) :
    convectionForm l w w z =
      -(∑ i : Fin 2, ∫ x in Ω, ⟪z.val i.succ x,w.val 0 x i • w.val 0 x⟫_ℝ) := by
  unfold convectionForm
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [l.row_ae i w w] with x hx
  rw [hx]
  rfl

private theorem drift_eq (hL : Multiplies T Z L) (hB : Transported B L)
    (w : Cone.Rough.V Ω T) (z : V Ω) :
    ∀ᵐ t ∂time T, B w t z = -∫ x in Ω, ⟪z.val 0 x,turn (curl (w t).val x • Z t x)⟫_ℝ := by
  filter_upwards [hL,hB w] with t ht hb
  rw [hb z,L2.inner_def]
  apply congrArg Neg.neg
  apply integral_congr_ae
  let u := LocalizedBoundary.Spatial.curl Ω (w t)
  filter_upwards [turnField_ae (L t u),ht u] with x hx hx'
  rw [hx,hx']
  rfl

private theorem body_rate (l : VelocityInterpolation Ω K)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Lp E 2 (time T) →L[ℝ] Load Ω T) (B : Cone.Rough.V Ω T →L[ℝ] Load Ω T)
    (ν : ℝ) (f : Lp (LocalizedBoundary.Spatial.H Ω) 2 (time T)) (g : Lp E 2 (time T))
    (w : Cone.Rough.V Ω T) (z : LocalizedBoundary.Spatial.X Ω) :
    (fun r => rhs l ν w (source A f g + B w) r z) =ᵐ[time T]
    (fun r => velocityRHS l ν f w r z + A g r z + B w r z) := by
  filter_upwards [body_eq f,Lp.coeFn_add (body Ω T f) (A g),
    Lp.coeFn_add (source A f g) (B w)] with r hb hs ha
  simp only [rhs,Pi.add_apply,ha]
  simp only [source,Pi.add_apply,hs,hb,add_apply,
    velocityRHS_apply,Pi.zero_apply,inner_zero_right]
  change _ + (⟪val Ω z,f r⟫_ℝ + _ + _) = _
  abel

private theorem load_eq (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (B : Cone.Rough.V Ω T →L[ℝ] Load Ω T) (ν : ℝ) (f : Reset.Drive Ω T)
    {a : Planar.ArcControl.Arcs Ω Γ} (g : Cone.Rough.Signals a T)
    (w : Cone.Rough.V Ω T) (z : LocalizedBoundary.Spatial.X Ω) :
    (fun t => rhs l ν w (source (wallMap Ω T ν) f (wallSignal dom a T g) + B w) t z)
      =ᵐ[time T] (fun t => velocityRHS l ν f w t z +
        ν * ⟪g t,traceMap dom a (tangent Ω z)⟫_ℝ + B w t z) := by
  let W := wallSignal dom a T g
  refine (body_rate l (wallMap Ω T ν) B ν f W w z).trans ?_
  filter_upwards [wallMap_ae ν W,wallSignal_ae dom g] with t hm hg
  exact congrArg (fun u => velocityRHS l ν f w t z + u + B w t z)
    ((hm z).trans (congrArg (ν * ·) ((dual_eval (W t) z).symm.trans
      ((congrArg (fun u => dualInput Ω u (tangent Ω z)) hg).trans
        (insertion_eq dom (g t) (tangent Ω z))))))

private theorem source_eq (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hL : Multiplies T Z L) (hB : Transported B L) (ν : ℝ) (f : Forcing Ω T)
    (g : ScalarWall c T) (w : Cone.Rough.V Ω T) (z : V Ω) :
    (fun t => rhs l ν w (source (wallMap Ω T ν) f (wallSignal dom c.original T g) + B w) t z)
      =ᵐ[time T] (fun t => rate (c := c) ν (f t) (Z t) (w t) z (g t)
        (traceMap dom c.original (tangent Ω z))) := by
  refine (load_eq (a := c.original) dom l B ν f g w z).trans ?_
  filter_upwards [drift_eq hL hB w z] with t ht
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) ht
  refine (velocityRHS_apply l ν f w t z).trans ?_
  exact (congrArg (fun q => ⟪z.val 0,f t⟫_ℝ - ν * ⟪curl z.val,curl (w t).val⟫_ℝ - q)
    (convection_eq l (w t) z)).trans (sub_neg_eq_add _ _)

private theorem evaluable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ → E →L[ℝ] ℝ} (hd : MemLp D 2 (time T)) (z : E) :
    MemLp (fun r => D r z) 2 (time T) :=
  hd.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ z)

private theorem normal_iff (hY : ProfileLift p.original Y) (u : L2 Ω) (r : ℝ) :
    Normal p r (u + r • Y) ↔ u ∈ Solenoidal Ω := by
  have he (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) :
      ((∫ x in Ω, ⟪gradient ψ x,(u + r • Y) x⟫_ℝ) =
        ∫ y in region c, ψ (c.ξ y) * (r * (p.v y - p.u y))) ↔
      ⟪gradTest Ω ψ hψ hk,u⟫_ℝ = 0 := by
    have hf (v : L2 Ω) : ⟪gradTest Ω ψ hψ hk,v⟫_ℝ = ∫ x in Ω, ⟪gradient ψ x,v x⟫_ℝ :=
      LocalizedBoundary.Spatial.inner_ofTest Ω (gradient ψ) (continuous_gradient hψ)
        (compact_gradient hk) v
    have ha : ⟪gradTest Ω ψ hψ hk,Y⟫_ℝ =
        ∫ y in region c, ψ (c.ξ y) * (p.v y - p.u y) := (hf Y).trans (hY.normal ψ hψ hk)
    have hb : (∫ y in region c, ψ (c.ξ y) * (r * (p.v y - p.u y))) =
        r * ∫ y in region c, ψ (c.ξ y) * (p.v y - p.u y) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)
    rw [← hf,inner_add_right,real_inner_smul_right,ha,hb,add_eq_right]
  exact ⟨fun h ψ hψ hk => (he ψ hψ hk).mp (h ψ hψ hk),
    fun h ψ hψ hk => (he ψ hψ hk).mpr (h ψ hψ hk)⟩

private theorem endpoint_iff (dom : Domain Ω Γ) (hY : ProfileLift p.original Y)
    (x : Solenoidal Ω) (f : Forcing Ω T) (hα : Continuous α)
    (g : ScalarWall c T) (y : V Ω) :
    Endpoint p Y ν T x f α g y ↔ Reflection.Terminal (c := c.original) dom Y ν T x f α g y := by
  constructor
  · rintro ⟨τ,hτ,w,U,hc,hi,ht,hw,hy,he⟩
    have htau := trace_unique dom c.original τ hτ
    obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
    obtain ⟨M,hM,hvel⟩ := hY.velocity dom hα T
    obtain ⟨L,B,hL,hB,_⟩ := hvel.transport hM dom.isOpen
    refine ⟨K,l,w,U,⟨wallSignal_trace (c := c.original) dom g,L,B,hL,hB,⟨hc,hi,
      fun t h => (normal_iff hY _ _).mp (ht t h),hw,?_⟩⟩,hy⟩
    intro t h z
    rw [htau] at he
    exact ((he z).2 t h).trans (congrArg (⟪z.val 0,x.val⟫_ℝ + ·)
      (interval_congr (source_eq dom l hL hB ν f g w z).symm h))
  · rintro ⟨K,l,w,U,⟨_,L,B,hL,hB,hu⟩,hy⟩
    refine ⟨(traceMap dom c.original).comp (tangent Ω),
      fun z ψ hψ _ hz => trace_normal dom c.original z hψ hz,
      w,U,hu.continuous,hu.initial,
      fun t h => (normal_iff hY _ _).mpr (hu.tangent t h),hu.agrees,hy,?_⟩
    intro z
    have hr := source_eq dom l hL hB ν f g w z
    refine ⟨?_,fun t h => ?_⟩
    · have hm := evaluable (E := LocalizedBoundary.Spatial.X Ω) (Cone.Rough.Path.dual hu) z
      exact hm.ae_eq hr
    exact (Cone.Rough.Path.equation hu t h z).trans (congrArg (⟪z.val 0,x.val⟫_ℝ + ·)
      (interval_congr hr h))

private theorem joint_exists (dom : Domain Ω Γ) (hY : ProfileLift p.original Y)
    (hφ : Inlet.Trace c.original φ) (hne : ∃ y, φ y ≠ 0) (hν : 0 < ν) (hT : 0 < T)
    (hα : Pulse 0 T α) (x : Solenoidal Ω) (f : Forcing Ω T)
    {g : Cone.Rough.Signals c.original T} {K : ℝ} {l : VelocityInterpolation Ω K}
    {w : Cone.Rough.V Ω T} {U : ℝ → L2 Ω} (hg : Cone.Rough.JointTrace c.original φ α g)
    (hu : Cone.Rough.Solution l ν x.val (fun t => α t • Y) f
      (wallSignal dom c.original T g) w U) :
    ∃ m : Flow ν T (⇑f) (wall p φ α), m.U 0 = x.val ∧ m.U T = U T := by
  obtain ⟨a,ha,ht,hsub⟩ : ∃ a, 0 < a ∧ a < T ∧ tsupport α ⊆ Icc a T := by
    rcases (tsupport α).eq_empty_or_nonempty with he | he
    · exact ⟨_,half_pos hT,half_lt_self hT,by simp [he]⟩
    obtain ⟨a,ha,hm⟩ := IsCompact.exists_isMinOn hα.2.1 he continuous_id.continuousOn
    exact ⟨a,(hα.2.2 ha).1,(hα.2.2 ha).2,fun _ ht => ⟨hm ht,(hα.2.2 ht).2.le⟩⟩
  obtain ⟨u,he,m,h₀,h₁⟩ := Cone.Rough.one_profile_endpoint dom hY hφ hne hν ha ht
    hα.1 hsub (F := ⇑f) .rfl hg hu
  exact ⟨Flow.ofMotion m,h₀,h₁.trans he⟩

private theorem joint_iff (dom : Domain Ω Γ) (hY : ProfileLift p.original Y)
    (hφ : Inlet.Trace c.original φ) (hne : ∃ y, φ y ≠ 0) (hν : 0 < ν) (hT : 0 < T)
    (hα : Pulse 0 T α) (x : Solenoidal Ω) (f : Forcing Ω T) (y : V Ω) :
    (∃ m : Flow ν T (⇑f) (wall p φ α), m.U 0 = x.val ∧ m.U T = y.val 0) ↔
      ∃ g : Cone.Rough.Signals c.original T, Cone.Rough.JointTrace c.original φ α g ∧
        Reflection.Terminal dom Y ν T x f α g y := by
  constructor
  · rintro ⟨m,h₀,h₁⟩
    obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
    obtain ⟨g,hg⟩ := Cone.Rough.joint_trace hφ hα.1.continuous T
    obtain ⟨M,hM,hvel⟩ := hY.velocity dom hα.1.continuous T
    obtain ⟨w,U,hu⟩ := Cone.Rough.solve dom hν hT l x.property hvel hM f
      (wallSignal_trace dom g)
    obtain ⟨v,hv,he⟩ := joint_exists dom hY hφ hne hν hT hα x f hg hu
    have hF : MemLp (⇑f) 2 (volume.restrict (Ioo 0 T)) :=
      (Lp.memLp f).mono_measure (Measure.restrict_mono_set _ Ioo_subset_Icc_self)
    have heq := v.motion.unique m.motion dom hν hF (hv.trans h₀.symm)
    exact ⟨g,hg,K,l,w,U,hu,he.symm.trans ((heq (right_mem_Icc.mpr hT.le)).trans h₁)⟩
  · rintro ⟨g,hg,K,l,w,U,hu,he⟩
    obtain ⟨m,h₀,h₁⟩ := joint_exists dom hY hφ hne hν hT hα x f hg hu
    exact ⟨m,h₀,h₁.trans he⟩

private theorem available_iff (dom : Domain Ω Γ) (hY : ProfileLift p.original Y)
    (hφ : Inlet.Trace c.original φ) (hne : ∃ y, φ y ≠ 0)
    {n : ℕ} {P : Fin n → ℝ → ℝ} :
    Available p Y φ P ↔ Reflection.AvailableList dom c.original Y φ P := by
  constructor
  · intro h ν T η ε hν hT hη hε K L _ _ _ _ _ _ X f A D hA hD
    obtain ⟨B,hB,he,δ,hδ,γ,hγ,hm,ha⟩ := h ν T η ε hν hT hη hε K L X f A D
      (family_iff.mpr hA) (fun j => family_iff.mpr (hD j))
    refine ⟨B,family_iff.mp hB,he,fun i t => (hm i t).trans_lt hδ,?_⟩
    intro k i
    obtain ⟨u,v,b,hm,hb,hv,hd⟩ := ha k i
    obtain ⟨g,hg,hu⟩ := (joint_iff dom hY hφ hne hν hT (hB.1 i) (X k) (f k) u).mp hm
    exact ⟨g,b,u,v,hg,hb,hu,
      (endpoint_iff dom hY _ _ ((family_iff.mpr hA).1 i).1.continuous b v).mp hv,hd.trans_lt hγ⟩
  · intro h ν T η ε hν hT hη hε K L _ _ _ _ _ _ X f A D hA hD
    obtain ⟨B,hB,he,hm,ha⟩ := h ν T (η/2) (ε/2) hν hT (half_pos hη) (half_pos hε)
      K L X f A D
      (family_iff.mp hA) (fun j => family_iff.mp (hD j))
    refine ⟨B,family_iff.mpr hB,he,_,half_lt_self hη,_,half_lt_self hε,fun i t => (hm i t).le,?_⟩
    intro k i
    obtain ⟨g,b,u,v,hg,hb,hu,hv,hd⟩ := ha k i
    exact ⟨u,v,b,
      (joint_iff dom hY hφ hne hν hT ((family_iff.mpr hB).1 i) (X k) (f k) u).mpr
        ⟨g,hg,hu⟩,hb,
      (endpoint_iff dom hY _ _ (hA.1 i).1.continuous b v).mpr hv,hd.le⟩

end Saturation

private theorem localSaturation_iff (d : SmoothDomain Ω) (hΓ : Accessible Ω Γ)
    (hφ : Inlet.Trace c.original φ) (ho : Inlet.Overlap p.original φ) :
    LocalSaturation p φ ↔ Reflection.LocalSaturation (d.access hΓ) p.original φ := by
  obtain ⟨r,_,hr⟩ := ho
  have hne : ∃ y, φ y ≠ 0 := ⟨r,left_ne_zero_of_mul hr⟩
  constructor
  · rintro ⟨Y,hY,a,b,ha,hab,hb,hd,h⟩
    have hu := Saturation.harmonic_iff.mp hY
    exact ⟨Y,hu,a,b,ha,hab,hb,hd,fun n P hP =>
      (Saturation.available_iff (d.access hΓ) hu hφ hne).mp (h n P hP)⟩
  · rintro ⟨Y,hY,a,b,ha,hab,hb,hd,h⟩
    exact ⟨Y,Saturation.harmonic_iff.mpr hY,a,b,ha,hab,hb,hd,fun n P hP =>
      (Saturation.available_iff (d.access hΓ) hY hφ hne).mpr (h n P hP)⟩

/-- Theorem 7.1. With nontrivial overlap, absence of a reflecting symmetry
is equivalent to local saturation, to uniform approximation together with
exact observation matching, and to detection from rest. -/
theorem reflection_criterion (d : SmoothDomain Ω) (hΓ : Accessible Ω Γ)
    (p : Densities c) {φ : ℝ → ℝ} (hφ : InletTrace c φ)
    (ho : ∃ y ∈ Ioo 0 c.L, φ y * deriv p.u y ≠ 0) :
    (NoReflection p φ ↔ LocalSaturation p φ) ∧
    (NoReflection p φ ↔ Uniform p φ ∧ Steers p φ) ∧
    (NoReflection p φ ↔ FromRest p φ) := by
  have dom := d.access hΓ
  have h : Inlet.Trace c.original φ := ⟨hφ.1,hφ.2⟩
  obtain ⟨hl,he,hr⟩ := Theorems.theorem_7_1 (p := p.original) dom h ho
  refine ⟨hl.trans (localSaturation_iff d hΓ h ho).symm,⟨fun h₀ => ?_,fun hs => ?_⟩,hr.trans (rest_iff dom).symm⟩
  · obtain ⟨hu,hm⟩ := he.mp h₀
    exact ⟨uniform_of_original hu,steers_of_matching d hΓ hm⟩
  · exact hr.mpr ((matching_of_steers hs.2).from_rest dom)

/-- Corollary 7.2, the control assertion. The moment uses only the inlet.
It suffices for every outlet, placement and smooth simply connected domain. -/
theorem integral_criterion (d : SmoothDomain Ω) (hΓ : Accessible Ω Γ) (p : Densities c)
    {φ : ℝ → ℝ} (hφ : InletTrace c φ) (hm : moment p φ ≠ 0) :
    NoReflection p φ ∧ LocalSaturation p φ ∧ Uniform p φ ∧ Steers p φ ∧ FromRest p φ := by
  have h : Inlet.Trace c.original φ := ⟨hφ.1,hφ.2⟩
  have htest := Inlet.test_of_moment (p := p.original) h hm
  have hn : NoReflection p φ := Reflection.noReflection_of_test h htest
  have hc := reflection_criterion d hΓ p hφ htest.1
  obtain ⟨hu,hs⟩ := hc.2.1.mp hn
  exact ⟨hn,hc.1.mp hn,hu,hs,hc.2.2.mp hn⟩

open scoped SingleControl.HeightTopology

private def densityHomeomorph (c : Arcs Ω Γ) :
    Densities c ≃ₜ Planar.ArcControl.Densities c.original where
  toFun p := p.original
  invFun p := ⟨p.u,p.v,p.smooth_u,p.smooth_v,p.in_pos,p.in_off,p.out_pos,p.out_off,p.mass_u,p.mass_v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.mpr
    (continuous_induced_dom (f := densityPair (c := c)))
  continuous_invFun := continuous_induced_rng.mpr
    (HeightTopology.continuous_profiles (c := c.original))

private theorem pullback_open_dense {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {A : Set X} {B : Set Y} (ho : IsOpen B) (hd : Dense B)
    (he : ∀ x, x ∈ A ↔ e x ∈ B) : IsOpen A ∧ Dense A := by
  rw [show A = e ⁻¹' B from Set.ext he]
  exact ⟨ho.preimage e.continuous,hd.preimage e.isOpenMap⟩

private theorem moment_joint (c : Arcs Ω Γ) :
    IsOpen {z : Densities c × InletSignal c | moment z.1 z.2 ≠ 0} ∧
    Dense {z : Densities c × InletSignal c | moment z.1 z.2 ≠ 0} := by
  let e : (Densities c × InletSignal c) ≃ₜ HeightTopology.Data c.original :=
    (densityHomeomorph c).prodCongr (Homeomorph.refl (InletSignal c))
  exact pullback_open_dense e (HeightTopology.moment_open c.original)
    (HeightTopology.moment_dense c.original) (fun _ => Iff.rfl)

private theorem moment_outlet {φ : InletSignal c} (hn : φ ≠ 0) (g : ℝ → ℝ) :
    IsOpen {p : {q : Densities c // q.v = g} | moment p.val φ ≠ 0} ∧
    Dense {p : {q : Densities c // q.v = g} | moment p.val φ ≠ 0} := by
  let e := (densityHomeomorph c).subtype (p := fun p => p.v = g) (q := fun p => p.v = g)
    (fun _ => Iff.rfl)
  obtain ⟨ho,hd⟩ := HeightTopology.moment_fixed_trace (c := c.original) (φ := φ) hn g
  exact pullback_open_dense e ho hd (fun _ => Iff.rfl)

/-- Corollary 7.2. The nonzero moment test is open and dense jointly,
with the inlet fixed, or with a nonzero trace fixed. Either fixed-data
version still holds when the outlet is fixed as well. -/
theorem generic_moment (c : Arcs Ω Γ) :
    (IsOpen {z : Densities c × InletSignal c | moment z.1 z.2 ≠ 0} ∧
      Dense {z : Densities c × InletSignal c | moment z.1 z.2 ≠ 0}) ∧
    (∀ f : ℝ → ℝ,
      IsOpen {z : {p : Densities c // p.u = f} × InletSignal c | moment z.1.val z.2 ≠ 0} ∧
      Dense {z : {p : Densities c // p.u = f} × InletSignal c | moment z.1.val z.2 ≠ 0}) ∧
    (∀ p : Densities c,
      IsOpen {φ : InletSignal c | moment p φ ≠ 0} ∧ Dense {φ : InletSignal c | moment p φ ≠ 0}) ∧
    ∀ φ : InletSignal c, φ ≠ 0 →
      (IsOpen {p : Densities c | moment p φ ≠ 0} ∧ Dense {p : Densities c | moment p φ ≠ 0}) ∧
      ∀ g : ℝ → ℝ,
        IsOpen {p : {q : Densities c // q.v = g} | moment p.val φ ≠ 0} ∧
        Dense {p : {q : Densities c // q.v = g} | moment p.val φ ≠ 0} := by
  have h : ∀ p : Densities c,
      IsOpen {φ : InletSignal c | moment p φ ≠ 0} ∧ Dense {φ : InletSignal c | moment p φ ≠ 0} :=
    fun p => HeightTopology.moment_fixed_profile p.original
  refine ⟨moment_joint c,?_,h,?_⟩
  · intro f
    have hc : Continuous (fun z : {p : Densities c // p.u = f} × InletSignal c => (z.1.val,z.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    refine ⟨(moment_joint c).1.preimage hc,?_⟩
    rintro ⟨p,φ⟩
    have hs : Continuous (fun ψ : InletSignal c => (p,ψ)) := continuous_const.prodMk continuous_id'
    refine closure_mono ?_ (mem_closure_image hs.continuousAt ((h p.val).2 φ))
    rintro _ ⟨ψ,hψ,rfl⟩
    exact hψ
  · intro φ hn
    have hc : Continuous (fun p : Densities c => (p,φ)) := continuous_id'.prodMk continuous_const
    refine ⟨⟨(moment_joint c).1.preimage hc,?_⟩,moment_outlet hn⟩
    intro p
    have hd := (moment_outlet hn p.v).2 ⟨p,rfl⟩
    refine closure_mono ?_ (mem_closure_image continuous_subtype_val.continuousAt hd)
    rintro _ ⟨q,hq,rfl⟩
    exact hq

private def Flow.ofCombination {q : ℝ → ℝ} {t : ℝ}
    (u : Planar.ArcControl.Trajectory p.original q φ ν T F (fun τ => t * α τ) α) :
    Flow ν T F (combinedWall p q φ t α) :=
  ⟨u.U,u.u,u.ω,u.Dω,u.continuous,u.energy,u.value,u.curl,u.curl_continuous,u.curl_energy,
    u.momentum,u.normal,u.vorticity⟩

private theorem combined_of_original (d : SmoothDomain Ω) {q : ℝ → ℝ} {t : ℝ}
    (h : Theorems.Combined p.original q φ t) : Combined p q φ t := by
  intro ν T b ε ζ hν hb ht hε hζ
  have hT := hb.trans ht.le
  constructor
  · intro x hx F hf k hk v U G hG
    obtain ⟨n,hn,g,hg,hs,he⟩ := hG.reduce hk d
    obtain ⟨α,ha,y,⟨u,hi,hf'⟩,hu,hd,hm⟩ :=
      h.2 ν T b ε ζ hν hb ht hε hζ x hx F hf n hn g v U hG.1 hg hs
    exact ⟨α,⟨ha.smooth,ha.compact,ha.support⟩,⟨ha.zero,ha.sup_lt hT⟩,
      Flow.ofCombination u,y,hi,hf',hu,hd,he y hm⟩
  · intro R hR A hA hAc B hB hBc
    obtain ⟨α,ha,γ,hγ,hu⟩ := h.1.2 ν T b ε ζ hν hb ht hε hζ R hR A hA hAc B hB hBc
    refine ⟨α,⟨fun v => ?_,ha.common,ha.joint⟩,γ,hγ,?_⟩
    · have hv := ha.valid v
      exact ⟨⟨hv.smooth,hv.compact,hv.support⟩,hv.zero,hv.sup_lt hT⟩
    · intro x hx hR f hf F hF v
      obtain ⟨y,⟨u,hi,hf'⟩,hd⟩ := hu x hx hR f hf F hF v
      exact ⟨Flow.ofCombination u,y,hi,hf',hd⟩

/-- Corollary 7.4. A fixed nonzero trace has at most one exceptional parameter.
A single countable exceptional set suffices simultaneously for all nonzero
traces. The bounded ratio also guarantees existence of a working parameter. -/
theorem fixed_combination (d : SmoothDomain Ω) (hΓ : Accessible Ω Γ) (p : Densities c)
    (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) (hs : ∀ y ∉ region c, q y = 0)
    (hz : (∫ y, q y) = 0) (hb : ∃ C : ℝ, ∀ y ∈ region c, |q y / (p.v y - p.u y)| ≤ C)
    (hm : StrictMonoOn (q / (p.v - p.u)) (Ioo 0 c.L) ∨ StrictAntiOn (q / (p.v - p.u)) (Ioo 0 c.L)) :
    (∀ φ, InletTrace c φ → φ ≠ 0 →
      {t : {s // Allowed p q s} | ¬ Combined p q φ t.val}.Subsingleton ∧
      ∃ t, Allowed p q t ∧ Combined p q φ t) ∧
    {t : {s // Allowed p q s} | ∃ φ, InletTrace c φ ∧ φ ≠ 0 ∧ ¬ Combined p q φ t.val}.Countable := by
  have dom := d.access hΓ
  obtain ⟨one,many⟩ := Theorems.corollary_7_4 (p := p.original) dom ⟨hq,hs⟩ hz hm
  constructor
  · intro φ hφ hne
    have ht : Inlet.Trace c.original φ := ⟨hφ.1,hφ.2⟩
    obtain ⟨t,ha,h⟩ := Theorems.good_combination (p := p.original) dom ⟨hq,hs⟩ hz hb hm ht hne
    refine ⟨?_, t,ha,combined_of_original d h⟩
    intro i hi j hj
    exact one φ ht hne (x := i) (y := j) (fun h => hi (combined_of_original d h))
      (fun h => hj (combined_of_original d h))
  · apply many.mono
    rintro i ⟨φ,ht,hne,h⟩
    exact ⟨φ,⟨ht.1,ht.2⟩,hne,fun h' => h (combined_of_original d h')⟩

/-- Remark 1.1. Each regional mean velocity is a linear observation.
No rank condition is needed for it. The mixed readings are smooth, so surjectivity suffices. -/
theorem regional_observations (d : SmoothDomain Ω) {n : ℕ} (D : Fin n → Set Plane)
    (hD : ∀ i, D i ⊆ Ω) (A B : Fin n → EuclideanSpace ℝ (Fin k))
    (P : Fin n → Vec →L[ℝ] EuclideanSpace ℝ (Fin k)) (v : V Ω) (U : Set (V Ω)) (hU : U ∈ 𝓝 v) :
    (∀ i, Observation v U (fun y => meanVelocity (D i) y)) ∧
    ContDiff ℝ ∞ (readings D A B P : V Ω → EuclideanSpace ℝ (Fin k)) ∧
    (Function.Surjective (fderiv ℝ (readings D A B P) v) → Observation v U (readings D A B P)) := by
  have hs : ContDiff ℝ ∞ (readings D A B P : V Ω → EuclideanSpace ℝ (Fin k)) :=
    Region.combination_smooth d.bounded hD A B P
  refine ⟨fun i => ?_,hs,fun h => ⟨hU,Or.inl ⟨(hs.of_le (by simp)).contDiffOn,h⟩⟩⟩
  exact ⟨hU,Or.inr ⟨Region.meanVelocityL d.bounded (D i),
    funext fun y => (Region.meanVelocity_linear d.bounded (hD i) y).2.symm⟩⟩

end PlanarControl.Bounded
end

/-! # Periodic control by a single fixed three-vortex force -/

@[expose] public noncomputable section
namespace PlanarControl.Flat
open Set MeasureTheory
open scoped ComplexConjugate ContDiff

/-! ## Identification with the normed Sobolev space and energy solution -/

section
open ControlFoundations.SobolevObservations (forget)
open scoped Topology
attribute [local irreducible] FlowAnalysis.TorusSobolev.HasOrder

private theorem energy_iff {ν T : ℝ} {x : L2} {h u : ℝ → L2} :
    Energy ν T x h u ↔ ControlFoundations.Registry.Solution ν T x h u := by
  constructor
  · rintro ⟨a,b,c,d,e,f,g,i⟩
    exact ⟨a,b,c,d,e,f,g,i⟩
  · rintro ⟨a,b,c,d,e,f,g,i⟩
    exact ⟨a,b,c,d,e,f,g,i⟩

private theorem pressure_iff {ν T : ℝ} {h u : ℝ → L2} {p : ℝ → tests →ₗ[ℝ] ℝ} :
    Pressure ν T u h p ↔ ControlFoundations.MomentumPressure.FullMomentum ν T u h p := by
  constructor
  · rintro ⟨ho,hn,hi,hm⟩
    refine ⟨ho,hn,hi,fun φ hφ => ?_⟩
    obtain ⟨q,hq,h⟩ := hm φ hφ
    have he : q = ControlFoundations.MomentumPressure.divTest φ hφ := by
      apply Subtype.ext
      funext x
      have h₁ := hq (period • x)
      have h₂ := ControlFoundations.MomentumPressure.divTest_apply φ hφ (ControlFoundations.Registry.period • x)
      rw [inv_smul_smul₀ (show period ≠ 0 from ControlFoundations.Registry.period_pos.ne')] at h₁
      rw [inv_smul_smul₀ ControlFoundations.Registry.period_pos.ne'] at h₂
      exact h₁.trans h₂.symm
    rw [he] at h
    exact h
  · rintro ⟨ho,hn,hi,hm⟩
    exact ⟨ho,hn,hi,fun φ hφ => ⟨_, ControlFoundations.MomentumPressure.divTest_apply φ hφ, hm φ hφ⟩⟩

private theorem regular_of_path {m : ℕ} {T : ℝ} {u : ℝ → L2}
    (h : ControlFoundations.DelayedBounds.Regular m T u) : Regular m T u := by
  intro c hc
  obtain ⟨⟨w,hw,he⟩,hm⟩ := h c hc
  refine ⟨fun t ht => ?_,hm⟩
  have hval : ∀ s ∈ Icc c T, forget m (w s) = u s := he
  have eq (s : ℝ) (hs : s ∈ Icc c T) : hsNorm m (u s - u t) = period * ‖w s - w t‖ := by
    rw [← hval s hs, ← hval t ht]
    exact ControlFoundations.SobolevObservations.hsNorm_eq m (w s - w t)
  refine ⟨?_,(((hw t ht).sub continuousWithinAt_const).norm.const_mul period).congr eq (eq t ht)⟩
  rw [← hval t ht]
  exact ControlFoundations.SobolevNorm.memHs m (w t)

private theorem solves_of_strong {ν T : ℝ} {r : ℕ} {x : L2} {h u : ℝ → L2}
    (hu : SingleControl.Periodic.StrongSolution ν T r x h u) : Solves ν T r x h u := by
  obtain ⟨he,hw,hr,p,hp,hq⟩ := hu
  exact ⟨energy_iff.mpr he,fun w h => hw w (energy_iff.mp h),regular_of_path hr,
    p,pressure_iff.mpr hp,fun q h => hq q (pressure_iff.mp h)⟩

variable {r k : ℕ}

/-- The underlying L² field of a Sobolev velocity. -/
def embed (r : ℕ) : Planar.Periodic.V r →L[ℝ] L2 :=
  (forget r).domRestrict (Planar.Periodic.V r)

private theorem mem_iff {x : L2} :
    x ∈ V r ↔ ∃ v : Planar.Periodic.V r, embed r v = x :=
  (Planar.Periodic.mem_V_iff r x).symm

private theorem embed_mem (v : Planar.Periodic.V r) : embed r v ∈ V r :=
  mem_iff.mpr ⟨v,rfl⟩

private theorem norm_embed (v : Planar.Periodic.V r) :
    hsNorm r (embed r v) = period * ‖v‖ :=
  ControlFoundations.SobolevObservations.hsNorm_eq r v.val

private theorem norm_small {x y : Planar.Periodic.V r} {δ : ℝ} (h : dist y x < δ / period) :
    hsNorm r (embed r y - embed r x) < δ := by
  change hsNorm r (embed r (y-x)) < δ
  rw [norm_embed,mul_comm period,← dist_eq_norm y x]
  exact (lt_div_iff₀ (show 0 < period from ControlFoundations.Registry.period_pos)).mp h

private theorem open_preimage {U : Set L2} (hU : OpenIn r U) :
    IsOpen (embed r ⁻¹' U) := by
  apply Metric.isOpen_iff.mpr
  intro x hx
  obtain ⟨_,δ,hδ,h⟩ := hU (embed r x) hx
  exact ⟨δ / period,div_pos hδ ControlFoundations.Registry.period_pos,
    fun y hy => h _ (embed_mem y) (norm_small (Metric.mem_ball.mp hy))⟩

private theorem linear_on_V {L : L2 → Fin k → ℝ} (hL : BoundedLinear r L) :
    ∃ A : Planar.Periodic.V r →L[ℝ] (Fin k → ℝ), ∀ v, A v = L (embed r v) := by
  obtain ⟨ha,hs,K,hK⟩ := hL
  let A : Planar.Periodic.V r →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun v => L (embed r v)
      map_add' := fun v w => by
        rw [map_add]
        exact ha _ (embed_mem v) _ (embed_mem w)
      map_smul' := fun c v => by
        rw [map_smul]
        exact hs c _ (embed_mem v) }
  have h (v : Planar.Periodic.V r) : ‖A v‖ ≤ (K * period) * ‖v‖ := by
    rw [mul_assoc,← norm_embed]
    exact hK _ (embed_mem v)
  exact ⟨A.mkContinuous _ h,fun _ => rfl⟩

private theorem observation_on_V {U : Set L2} (hU : OpenIn r U)
    {v : Planar.Periodic.V r} (hv : embed r v ∈ U) {G : L2 → Fin k → ℝ}
    (hG : RegularObservation r U (embed r v) G) :
    ContDiffOn ℝ 1 (G ∘ embed r) (embed r ⁻¹' U) ∧
    ∀ z, ∃ w : Planar.Periodic.V r, mean (embed r w) = 0 ∧ fderiv ℝ (G ∘ embed r) v w = z := by
  obtain ⟨D,hL,hC,hs⟩ := hG
  have ho := open_preimage hU
  have hp : 0 < period := ControlFoundations.Registry.period_pos
  have diff (x : Planar.Periodic.V r) (hx : embed r x ∈ U) :
      DifferentiableAt ℝ (G ∘ embed r) x ∧
      ∀ w, fderiv ℝ (G ∘ embed r) x w = D (embed r x) (embed r w) := by
    obtain ⟨A,hA⟩ := linear_on_V (hL _ hx)
    have hd : HasFDerivAt (G ∘ embed r) A x := by
      apply hasFDerivAt_iff_isLittleO.mpr
      apply Asymptotics.isLittleO_iff.mpr
      intro ε hε
      obtain ⟨δ,hδ,h⟩ := hC _ hx (ε / period) (div_pos hε hp)
      have hev : ∀ᶠ y in 𝓝 x, dist y x < δ / period :=
        Metric.eventually_nhds_iff.mpr ⟨_,div_pos hδ hp,fun _ hy => hy⟩
      filter_upwards [ho.mem_nhds hx,hev] with y hy hyδ
      have he := (h _ hy (norm_small hyδ)).1
      change ‖G (embed r y) - G (embed r x) - A (y-x)‖ ≤ ε * ‖y-x‖
      rw [hA]
      change ‖G (embed r y) - G (embed r x) - D (embed r x) (embed r (y-x))‖ ≤
        ε / period * hsNorm r (embed r (y-x)) at he
      rwa [norm_embed,← mul_assoc,div_mul_cancel₀ _ hp.ne'] at he
    exact ⟨hd.differentiableAt,fun w => by rw [hd.fderiv,hA]⟩
  constructor
  · refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) ho).mpr
      ⟨fun x hx => (diff x hx).1.differentiableWithinAt,by simp,contDiffOn_zero.mpr ?_⟩
    intro x hx
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    have hhalf := half_pos hε
    obtain ⟨δ,hδ,h⟩ := hC _ hx (ε / 2 / period) (div_pos hhalf hp)
    refine ⟨δ / period,div_pos hδ hp,fun y hy hyδ => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ hhalf.le ?_) (half_lt_self hε)
    intro w
    rw [sub_apply,(diff y hy).2,(diff x hx).2]
    have he := (h _ hy (norm_small hyδ)).2 _ (embed_mem w)
    rwa [norm_embed,← mul_assoc,div_mul_cancel₀ _ hp.ne'] at he
  · intro z
    obtain ⟨w,hw,hm,he⟩ := hs z
    obtain ⟨u,rfl⟩ := mem_iff.mp hw
    exact ⟨u,hm,((diff v hv).2 u).trans he⟩

/-! ## Every observation on the completed velocity space is admitted

Pass to the interior of the given neighbourhood and extend the observation to
the ambient L² space. Its values off Vʳ play no role in the estimates or the conclusion.
-/

private theorem embed_injective (r : ℕ) : Function.Injective (embed r) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

private theorem dist_small {x y : Planar.Periodic.V r} {δ : ℝ}
    (h : hsNorm r (embed r y - embed r x) < period * δ) : dist y x < δ := by
  change hsNorm r (embed r (y-x)) < period * δ at h
  rw [norm_embed, ← dist_eq_norm y x] at h
  exact lt_of_mul_lt_mul_left h (show 0 ≤ period from ControlFoundations.Registry.period_pos.le)

private theorem open_image {U : Set (Planar.Periodic.V r)} (ho : IsOpen U) :
    OpenIn r (embed r '' U) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨δ,hδ,h⟩ := Metric.isOpen_iff.mp ho x hx
  refine ⟨embed_mem x,period * δ,mul_pos ControlFoundations.Registry.period_pos hδ,?_⟩
  intro y hy hd
  obtain ⟨y,rfl⟩ := mem_iff.mp hy
  exact ⟨y,h (Metric.mem_ball.mpr (dist_small hd)),rfl⟩

/-- Extension to the ambient space by a set-theoretic left inverse to the inclusion. -/
def extension (G : Planar.Periodic.V r → Fin k → ℝ) (x : L2) :=
  G (Function.invFun (embed r) x)

theorem extension_embed (G : Planar.Periodic.V r → Fin k → ℝ) (x : Planar.Periodic.V r) :
    extension G (embed r x) = G x :=
  congrArg G (Function.leftInverse_invFun (embed_injective r) x)

/-- Every continuous linear observation on Vʳ is allowed, even if it is unbounded in L². -/
theorem linear_admissible (A : Planar.Periodic.V r →L[ℝ] (Fin k → ℝ)) :
    BoundedLinear r (extension A) := by
  have hp : 0 < period := ControlFoundations.Registry.period_pos
  refine ⟨?_,?_,‖A‖ / period,?_⟩
  · intro x hx y hy
    obtain ⟨v,rfl⟩ := mem_iff.mp hx
    obtain ⟨w,rfl⟩ := mem_iff.mp hy
    change extension A (embed r (v+w)) = _
    rw [extension_embed,extension_embed,extension_embed,map_add]
  · intro c x hx
    obtain ⟨v,rfl⟩ := mem_iff.mp hx
    change extension A (embed r (c • v)) = _
    rw [extension_embed,extension_embed,map_smul]
  · intro x hx
    obtain ⟨v,rfl⟩ := mem_iff.mp hx
    rw [extension_embed,norm_embed,← mul_assoc,div_mul_cancel₀ _ hp.ne']
    exact A.le_opNorm v

private theorem regular_admissible {U : Set (Planar.Periodic.V r)} (ho : IsOpen U)
    (v : Planar.Periodic.V r) (G : Planar.Periodic.V r → Fin k → ℝ)
    (hG : ContDiffOn ℝ 1 G U)
    (hs : ∀ z, ∃ w : Planar.Periodic.V r, mean (embed r w) = 0 ∧ fderiv ℝ G v w = z) :
    RegularObservation r (embed r '' U) (embed r v) (extension G) := by
  have hp : 0 < period := ControlFoundations.Registry.period_pos
  let D (x : L2) := extension (fderiv ℝ G (Function.invFun (embed r) x))
  have hd (x : Planar.Periodic.V r) : D (embed r x) = extension (fderiv ℝ G x) := by
    unfold D
    rw [Function.leftInverse_invFun (embed_injective r) x]
  obtain ⟨h₁,_,h₂⟩ := (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := 0) ho).mp hG
  have hc := contDiffOn_zero.mp h₂
  refine ⟨D,fun _ _ => linear_admissible _,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ ε hε
    have hεp := mul_pos hε hp
    have hdiff := ((h₁ x hx).differentiableAt (ho.mem_nhds hx)).hasFDerivAt
    obtain ⟨s,hs,h₃⟩ := Metric.eventually_nhds_iff.mp
      (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hdiff) hεp)
    obtain ⟨t,ht,h₄⟩ := Metric.continuousWithinAt_iff.mp (hc x hx) _ hεp
    refine ⟨period * min s t,mul_pos hp (lt_min hs ht),?_⟩
    rintro _ ⟨y,hy,rfl⟩ he
    obtain ⟨hys,hyt⟩ := lt_min_iff.mp (dist_small he)
    rw [hd,hd]
    constructor
    · change ‖extension G (embed r y) - extension G (embed r x) -
        extension (fderiv ℝ G x) (embed r (y-x))‖ ≤ ε * hsNorm r (embed r (y-x))
      rw [extension_embed,extension_embed,extension_embed,norm_embed,← mul_assoc]
      exact h₃ hys
    · intro w hw
      obtain ⟨w,rfl⟩ := mem_iff.mp hw
      rw [extension_embed,extension_embed,norm_embed,← mul_assoc]
      have hd' := h₄ hy hyt
      rw [dist_eq_norm] at hd'
      exact ((fderiv ℝ G y - fderiv ℝ G x).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right hd'.le (norm_nonneg _))
  · intro z
    obtain ⟨w,hw,hz⟩ := hs z
    exact ⟨embed r w,embed_mem w,hw,by rw [hd,extension_embed,hz]⟩

/-- Every C¹ observation in the normed-space theorem is covered by the explicit
hypotheses of the periodic statement, on a possibly smaller open neighbourhood. -/
theorem observation_admissible (v : Planar.Periodic.V r)
    {U : Set (Planar.Periodic.V r)} (hU : U ∈ 𝓝 v)
    (G : Planar.Periodic.V r → Fin k → ℝ) (hG : ContDiffOn ℝ 1 G U)
    (hs : ∀ z, ∃ w : Planar.Periodic.V r, mean (embed r w) = 0 ∧ fderiv ℝ G v w = z) :
    ∃ U' : Set L2, OpenIn r U' ∧ embed r v ∈ U' ∧ U' ⊆ embed r '' U ∧
      RegularObservation r U' (embed r v) (extension G) :=
  ⟨embed r '' interior U,open_image isOpen_interior,⟨v,mem_interior_iff_mem_nhds.mpr hU,rfl⟩,
    image_mono interior_subset,regular_admissible isOpen_interior v G (hG.mono interior_subset) hs⟩

end

/-- Theorem 2.3. Every chart and frame give a single explicit profile before any data
are chosen. The same terminal state matches all observations and approximates the target
in Hʳ. Arbitrary continuous linear observations require no rank condition. -/
theorem periodic_control {ω₀ : Set Torus} (ho : IsOpen ω₀) (hn : ω₀.Nonempty) :
    (∃ z a, Chart ω₀ z a) ∧
    ∀ z a, Chart ω₀ z a → ∀ e : ℂ ≃ₗᵢ[ℝ] ℂ, ∃ W : C(Torus, Plane),
    Formula e W z a ∧ (∀ W', Formula e W' z a → W' = W) ∧ tsupport W ⊆ ω₀ ∧
    ContDiff ℝ ∞ (lift W) ∧ (∀ x, divergence (lift W) x = 0) ∧ (∫ q, W q ∂haar) = 0 ∧ toL2 W ≠ 0 ∧
    (∀ (c : ℝ) (i : Fin 2), (fun q => (c • toL2 W) i q) =ᵐ[haar]
      fun q => (comp (ω₀.indicator (c • ⇑W) q) i : ℂ)) ∧
    ∀ r k : ℕ, 1 ≤ k → ∀ ν T b ε : ℝ, 0 < ν → 0 ≤ b → b < T → 0 < ε →
    ∀ x : L2, Velocity x → ∀ f : ℝ → L2, MemL2Hs (max 1 r - 1) T f →
    (∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) →
    ∀ v : L2, ∀ U : Set L2, OpenIn r U → v ∈ U → mean v = mean x + (∫ t in (0:ℝ)..T, mean (f t)) →
    ∀ G : L2 → Fin k → ℝ, RegularObservation r U v G ∨ BoundedLinear r G →
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
    ∃ u : ℝ → L2, Solves ν T r x (fun t => f t + α t • toL2 W) u ∧
    (∀ t ∈ Icc 0 T, mean (u t) = mean x + ∫ s in (0:ℝ)..t, mean (f s)) ∧
    u T ∈ U ∧ MemHs r (u T - v) ∧ hsNorm r (u T - v) < ε ∧ G (u T) = G v := by
  constructor
  · exact SingleControl.Periodic.exists_disk ho hn
  intro z a hchart e
  obtain ⟨ha,hi,hω⟩ := hchart
  obtain ⟨W,hW,hs,hp,_⟩ := SingleControl.PeriodicExtra.rotated_profile e ha hi hω
  refine ⟨W,hW,fun W' h => (hW.unique h).symm,hs,hp.smooth,hp.solenoidal,hp.mean_zero,hp.nonzero,
    hW.toL2_indicator_ae hω,?_⟩
  intro r k _ ν T b ε hν hb hT hε x hx f hf hr v U hU hv hm G hG
  obtain ⟨v,rfl⟩ := mem_iff.mp (hU v hv).1
  have hn := (open_preimage hU).mem_nhds (show v ∈ embed r ⁻¹' U from hv)
  have h : ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ u : ℝ → L2, SingleControl.Periodic.StrongSolution ν T r x (fun t => f t + α t • toL2 W) u ∧
      (∀ t ∈ Icc 0 T, mean (u t) = mean x + ∫ s in (0:ℝ)..t, mean (f s)) ∧
      ∃ y : Planar.Periodic.V r, embed r y = u T ∧ embed r y ∈ U ∧
        hsNorm r (u T - embed r v) < ε ∧ G (embed r y) = G (embed r v) := by
    rcases hG with hG | hG
    · obtain ⟨hc,hd⟩ := observation_on_V hU hv hG
      exact SingleControl.Theorems.theorem_2_3 ha hi hW hν hb hT hε hx hf hr v hm hn (G ∘ embed r) hc hd
    · obtain ⟨A,hA⟩ := linear_on_V hG
      obtain ⟨α,hα,hk,ht,u,hu,hmean,y,he,hy,hd,hmatch⟩ :=
        SingleControl.Theorems.RangeReduction.periodic_linear ha hi hW hν hb hT hε hx hf hr v hm hn A
      exact ⟨α,hα,hk,ht,u,hu,hmean,y,he,hy,hd,(hA y).symm.trans (hmatch.trans (hA v))⟩
  obtain ⟨α,hα,hk,ht,u,hu,hmean,y,he,hy,hd,hmatch⟩ := h
  refine ⟨α,hα,hk,ht,u,solves_of_strong hu,hmean,?_,?_,hd,?_⟩
  · rwa [← he]
  · rw [← he]
    exact (embed_mem (y-v)).2
  · rwa [← he]

section
open Planar.FourierControl (profiles seed seed_mean)
open Planar.FiniteControls (total Signals energy_total energy_data mean_representative)
open ControlFoundations.Registry (PrescribedForce IsSmooth)
open scoped Topology
attribute [local irreducible] FlowAnalysis.TorusSobolev.HasOrder

private theorem fourier_profiles (Z : Set (ℤ × ℤ)) : FourierModes Z (profiles Z) := by
  intro k b x
  cases b
  · exact Planar.FourierInteraction.physical_cosine k.val x
  · exact Planar.FourierInteraction.physical_sine k.val x

private theorem profiles_unique {Z : Set (ℤ × ℤ)} {P : Z × Bool → C(Torus, Plane)}
    (hp : FourierModes Z P) : P = profiles Z := by
  funext i
  ext1 q
  have he := (hp i.1 i.2 (rep q)).trans (fourier_profiles Z i.1 i.2 (rep q)).symm
  have hr : project (rep q) = q := by
    funext j
    fin_cases j <;> exact Quotient.out_eq _
  unfold lift at he
  rwa [hr] at he

private theorem fourier_observation {r k : ℕ} (hk : 1 ≤ k)
    {U : Set L2} (hU : OpenIn r U) {v : Planar.Periodic.V r} (hv : embed r v ∈ U)
    {G : L2 → Fin k → ℝ} (hG : RegularObservation r U (embed r v) G ∨ BoundedLinear r G) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ H : Planar.Periodic.V r → Fin n → ℝ,
      ContDiffOn ℝ 1 H (embed r ⁻¹' U) ∧
      (∀ z, ∃ w : Planar.Periodic.V r, mean (embed r w) = 0 ∧ fderiv ℝ H v w = z) ∧
      ∀ y, mean (embed r y) = mean (embed r v) → H y = H v → G (embed r y) = G (embed r v) := by
  rcases hG with hG | hG
  · obtain ⟨hc,hd⟩ := observation_on_V hU hv hG
    exact ⟨k,hk,G ∘ embed r,hc,hd,fun _ _ h => h⟩
  · obtain ⟨A,hA⟩ := linear_on_V hG
    obtain ⟨n,hn,H,hc,hd,he⟩ := SingleControl.Theorems.RangeReduction.periodic_test v A
    exact ⟨n,hn,H,hc.contDiffOn,hd,fun y hm h => (hA y).symm.trans ((he y hm h).trans (hA v))⟩

private theorem prescribed_sum {ι : Type} [Fintype ι] {T : ℝ} {r : ℕ}
    {f : ℝ → ControlFoundations.Registry.L2} {P : ι → C(ControlFoundations.Registry.Torus, ControlFoundations.Registry.Plane)}
    {α : ι → ℝ → ℝ} (hf : PrescribedForce r T f) (hp : ∀ i, IsSmooth (P i))
    (ha : Signals T α) : PrescribedForce r T (total f P α) := by
  classical
  let F (s : Finset ι) (t : ℝ) := f t + ∑ i ∈ s, α i t • ControlFoundations.Registry.toL2 (P i)
  suffices ∀ s, PrescribedForce r T (F s) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [F,Finset.sum_empty,add_zero] using hf
  | @insert i s hi ih =>
    have he : F (insert i s) = fun t => F s t + α i t • ControlFoundations.Registry.toL2 (P i) := by
      funext t
      simp only [F,Finset.sum_insert hi,add_assoc]
      rw [add_comm (α i t • ControlFoundations.Registry.toL2 (P i))]
    rw [he]
    exact ControlFoundations.EnergyComparison.prescribed_add_profile ih (hp i) (ha i).1.continuous

private theorem fourier_solution {Z : Set (ℤ × ℤ)} [Fintype Z] {ν T : ℝ} {r : ℕ}
    {f u : ℝ → ControlFoundations.Registry.L2} {x : ControlFoundations.Registry.L2} {α : Z × Bool → ℝ → ℝ}
    (hν : 0 < ν) (hT : 0 < T) (hf : ControlFoundations.Registry.MemL2Hs (max 1 r - 1) T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), ControlFoundations.Registry.IsReal (f t))
    (hx : ControlFoundations.Registry.Velocity x) (ha : Signals T α)
    (hu : ControlFoundations.Registry.Solution ν T x (total f (profiles Z) α) u) :
    Solves ν T r x (total f (profiles Z) α) u ∧
      mean (u T) = mean x + (∫ t in (0:ℝ)..T, mean (f t)) := by
  obtain ⟨ht,ht'⟩ := energy_total (energy_data hf) hr (profiles Z) ha
  constructor
  · apply solves_of_strong
    by_cases h : 2 ≤ r
    · have he : max 2 r = max 1 r := by omega
      have hp : PrescribedForce r T f := ⟨by rwa [he],hr⟩
      have hs (i : Z × Bool) : IsSmooth (profiles Z i) :=
        ControlFoundations.MomentumPressure.smooth_physical (seed Z i)
      obtain ⟨h₁,h₂,h₃,h₄⟩ := ControlFoundations.ScalarForcing.full_solution hν hT (prescribed_sum hp hs ha) hu
      rw [he] at h₃
      exact ⟨h₁,h₂,h₃,h₄⟩
    · have he : max 1 r = 1 := by omega
      unfold SingleControl.Periodic.StrongSolution
      rw [he]
      exact ⟨hu,Planar.Periodic.order_one_full hν hT ht ht' hu⟩
  · have hP (i : Z × Bool) : ControlFoundations.Registry.mean (ControlFoundations.Registry.toL2 (profiles Z i)) = 0 :=
      mean_representative (seed_mean Z i)
    have hm (t : ℝ) : ControlFoundations.Registry.mean (total f (profiles Z) α t) =
        ControlFoundations.Registry.mean (f t) := by
      rw [← ControlFoundations.ForcedMean.meanCLM_apply,total,map_add,map_sum]
      simp only [map_smul,ControlFoundations.ForcedMean.meanCLM_apply,hP,smul_zero,Finset.sum_const_zero,add_zero]
    have hmean := Planar.Periodic.energy_mean hT hx ht ht' hu
    simp only [hm] at hmean
    exact hmean

end

/-- Corollary 6.4, assertions (i) and (iii). The frequencies generate the
integer lattice and have two distinct lengths if and only if independent
smooth sine and cosine controls give the stated terminal control. -/
theorem fourier_control (Z : Set (ℤ × ℤ)) (hf : Z.Finite)
    (hz : ∀ k ∈ Z, k ≠ 0) (hs : ∀ k ∈ Z, -k ∈ Z) :
    let _ := hf.fintype
    (∃! P, FourierModes Z P) ∧
    ((AddSubgroup.closure Z = ⊤ ∧
      ∃ k ∈ Z, ∃ l ∈ Z, k.1 ^ 2 + k.2 ^ 2 ≠ l.1 ^ 2 + l.2 ^ 2) ↔
    ∀ P, FourierModes Z P →
    ∀ ν T ε : ℝ, 0 < ν → 0 < T → 0 < ε → ∀ r k : ℕ, 1 ≤ k →
    ∀ f : ℝ → L2, MemL2Hs (max 1 r - 1) T f →
    (∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) →
    ∀ x : L2, Velocity x → ∀ v : L2, ∀ U : Set L2, OpenIn r U → v ∈ U →
    mean v = mean x + (∫ t in (0:ℝ)..T, mean (f t)) →
    ∀ G : L2 → Fin k → ℝ, RegularObservation r U v G ∨ BoundedLinear r G →
    ∃ α : Z × Bool → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (α i) ∧ HasCompactSupport (α i) ∧ tsupport (α i) ⊆ Ioo 0 T) ∧
      ∃ u : ℝ → L2, Solves ν T r x (fun t => f t + ∑ i, α i t • toL2 (P i)) u ∧
        mean (u T) = mean v ∧ u T ∈ U ∧ MemHs r (u T - v) ∧
        hsNorm r (u T - v) < ε ∧ G (u T) = G v) := by
  let _ := hf.fintype
  have h := SingleControl.Theorems.corollary_6_4_symmetric Z hf hz hs
  have he := h.1.trans h.2
  refine ⟨⟨_,fourier_profiles Z,fun _ hp => profiles_unique hp⟩,?_,?_⟩
  · intro hl P hp ν T ε hν hT hε r k hk f hF hr x hx v U hU hv hm G hG
    rw [profiles_unique hp]
    obtain ⟨v,rfl⟩ := mem_iff.mp (hU v hv).1
    have hn := (open_preimage hU).mem_nhds (show v ∈ embed r ⁻¹' U from hv)
    obtain ⟨n,hn',H,hc,hd,heq⟩ := fourier_observation hk hU hv hG
    obtain ⟨α,ha,u,hu,y,hy,hyU,hclose,hmatch⟩ :=
      he.mp hl ν T ε hν hT hε r n hn' f hF hr x hx v hm _ hn H hc hd
    obtain ⟨hs,hm'⟩ := fourier_solution (r := r) hν hT hF hr hx ha hu
    have hy' : embed r y = u T := hy
    have hmean := hm'.trans hm.symm
    refine ⟨α,ha,u,hs,hmean,?_,?_,hclose,?_⟩
    · rwa [← hy']
    · rw [← hy']
      exact (embed_mem (y-v)).2
    · rw [← hy']
      exact heq y ((congrArg mean hy').trans hmean) hmatch
  · intro hcontrol
    apply he.mpr
    intro ν T ε hν hT hε r k hk f hF hr x hx v hm U hU G hG hsurj
    obtain ⟨U',ho,hv,hsub,hobs⟩ := observation_admissible v hU G hG hsurj
    obtain ⟨α,ha,u,hu,_,hmem,_,hclose,hmatch⟩ :=
      hcontrol _ (fourier_profiles Z) ν T ε hν hT hε r k hk f hF hr x hx (embed r v)
        U' ho hv hm (extension G) (Or.inl hobs)
    obtain ⟨y,hy,hy'⟩ := hsub hmem
    rw [← hy',extension_embed,extension_embed] at hmatch
    exact ⟨α,ha,u,energy_iff.mp hu.1,y,hy',hy,hclose,hmatch⟩

end PlanarControl.Flat
