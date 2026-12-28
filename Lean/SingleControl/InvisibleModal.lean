module
public import SingleControl.InvisibleExtension
public import SingleControl.ForceFloorEndpoint

/-! # First variation of the physical endpoint in a Dirichlet eigenbasis -/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

open EndpointRank Planar.ArcControl
variable {c : Arcs Ω Γ} {φ : ℝ → ℝ} {a : ℝ}


theorem wallForce_zero {B : Background Ω} (ht : 0 < T-a) (ν : ℝ) (n : Action B) :
    wallForce ht ν n 0 0 = 0 := by simp [wallForce]

theorem shift_zero (Ω : Set Plane) (ha : 0 < a) (T : ℝ)
    (hf : MemLp (0 : ℝ → H Ω) 2 (volume.restrict (Icc 0 T))) :
    (Planar.FreeControl.shift hf ha.le le_rfl).toLp _ = 0 := by
  exact MemLp.toLp_zero _

theorem heat_spec {dom : Domain Ω Γ} {T₀ : ℝ} (p : Products dom) (hT : 0 < T) (hν : 0 < ν)
    (D : (Coeff a T₀ true) →L[ℝ] Drift Ω T) {G : (Coeff a T₀ true) → Flux Ω T} {J : (Coeff a T₀ true) →L[ℝ] Flux Ω T}
    {s : (Coeff a T₀ true) → State Ω T} (hg : G 0 = 0) (hd : HasFDerivAt G J 0)
    (hs : DifferentiableAt ℝ s 0) (he : ∀ u, Evolves p hT ν 0 (D u) (G u) (s u)) :
    s 0 = 0 ∧ ∀ u, Heat ν 0 (J u) (fderiv ℝ s 0 u) := by
  obtain ⟨S,hS⟩ := heat_solver dom hν hT
  choose F hf ha using he
  have hstate (u : (Coeff a T₀ true)) : s u = S (F u) := (hf u).unique (hS _) hν
  have hzero : s 0 = 0 := by
    rw [hstate,zero_of_drift hν hT (hf 0) (sub_eq_zero.mp ((ha 0).trans hg)),map_zero]
  refine ⟨hzero,?_⟩
  let Q := fun u => act hT (D u + lift T p.M (s u).2) (s u).1
  have hq : HasFDerivAt Q (0 : (Coeff a T₀ true) →L[ℝ] Flux Ω T) 0 := by
    refine bilinear_zero (act hT) (u := fun u => D u + lift T p.M (s u).2)
      (v := fun u => (s u).1) ?_ hs.fst ?_ ?_
    · exact D.differentiableAt.add ((lift T p.M).differentiableAt.comp (0 : (Coeff a T₀ true)) hs.snd)
    · simp [hzero]
    · simp [hzero]
  have hF : F = G + Q := funext (fun u => sub_eq_iff_eq_add.mp (ha u))
  have hf' : HasFDerivAt F J 0 := by
    have hj := HasFDerivAt.add (𝕜 := ℝ) (E := Coeff a T₀ true) (F := Flux Ω T)
      (f := G) (g := Q) (x := 0) hd hq
    rw [add_zero,← hF] at hj
    exact hj
  have ht : s = S ∘ F := funext hstate
  have hd' : fderiv ℝ s 0 = S.comp J := by
    rw [ht]
    exact (S.hasFDerivAt.comp (0 : (Coeff a T₀ true)) hf').fderiv
  rw [hd']
  exact fun u => hS (J u)

theorem heat_zero {B : Background Ω} {dom : Domain Ω Γ} (ht : 0 < T-a)
    (hν : 0 < ν) (n : Action B) (k : Products dom)
    (s : Coeff a T true → State Ω (T-a)) (hs : AnalyticOnNhd ℝ s univ)
    (he : ∀ c, Evolves k ht ν 0 (wallDrift dom ht n c) (wallForce ht ν n 0 c) (s c)) :
    s 0 = 0 ∧ ∀ u, Heat ν 0 (wallLinear ht ν n u) (fderiv ℝ s 0 u) := by
  exact heat_spec (G := wallForce ht ν n 0) (s := s) k ht hν
    (wallDrift dom ht n) (wallForce_zero ht ν n)
    (wall_derivative ht ν n) (hs 0 (mem_univ _)).differentiableAt he

theorem lifted_heat [pa : GatePair] {d : Chart Ω Γ} {w : HarmonicLifts d} (l : TraceLifts w)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) :
    ∃ (B : Background Ω) (n : Action B) (s : Coeff a T true → State Ω (T-a)),
      B.j.val = l.velocity.second.val + (reconstruction w.mean.dom.curl_bijective l.scalar.value).val ∧
      s 0 = 0 ∧ AnalyticOnNhd ℝ s univ ∧
      (∀ u, Heat ν 0 (wallLinear (sub_pos.mpr hat) ν n u) (fderiv ℝ s 0 u)) ∧
      ∀ u : space a T true, Endpoint d ν T 0 0 (fun _ => 0) (Wall.scale u.val)
        (val Ω (velocity w.mean.dom (sub_pos.mpr hat) (s (weaken a T true u)))) := by
  have hf : MemLp (0 : ℝ → H Ω) 2 τ := MemLp.zero
  obtain ⟨A,B,hA,hB⟩ := l.backgrounds
  obtain ⟨m⟩ := A.action w.mean.dom
  obtain ⟨n⟩ := B.action w.mean.dom
  obtain ⟨k⟩ := products w.mean.dom
  obtain ⟨s,han,hs,hend⟩ := lifted_analytic l hA hB m n k hν ha hat hf (rest d ν a)
  have ht := sub_pos.mpr hat
  have he := shift_zero Ω ha T hf
  simp only [map_zero,he] at hs
  obtain ⟨hz,hmode⟩ := heat_zero ht hν n k s han hs
  exact ⟨B,n,s,hB,hz,han,hmode,hend⟩

theorem lifted_law [pa : GatePair] {d : Chart Ω Γ} {w : HarmonicLifts d} (l : TraceLifts w)
    {U : Switched.Stream} (hu : U.Harmonic Ω) {Z : Scalar Ω}
    (hZ : ⇑Z =ᵐ[volume.restrict Ω] U.ψ) (he : EqOn U.ψ l.scalar.ζ (frontier Ω))
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) :
    ∃ P : Coeff a T true → X Ω, P 0 = 0 ∧ AnalyticOnNhd ℝ P univ ∧
      (∀ u : space a T true, Endpoint d ν T 0 0 (fun _ => 0) (Wall.scale u.val)
        (val Ω (P (weaken a T true u)))) ∧
      ∀ (m : DirichletModes Ω) (u : space a T true) (i : m.ι),
        ⟪m.e i,curl Ω (fderiv ℝ P 0 (weaken a T true u))⟫_ℝ =
          gain ν T (m.l i) u.val * ⟪m.e i,(2/3:ℝ) • Z⟫_ℝ := by
  obtain ⟨B,n,s,hB,hz,han,hmode,hend⟩ := lifted_heat l hν ha hat
  have ht := sub_pos.mpr hat
  have hs' := (han 0 (mem_univ _)).differentiableAt
  let V := velocity w.mean.dom ht

  refine ⟨V ∘ s,by rw [Function.comp_apply,hz,map_zero],
    fun z h => (V.analyticAt _).comp (han z h),hend,?_⟩
  intro M u i
  rw [(V.hasFDerivAt.comp (0 : Coeff a T true) hs'.hasFDerivAt).fderiv]
  change ⟪M.e i,curl Ω (reconstruction w.mean.dom.curl_bijective
    ((fderiv ℝ s 0 (weaken a T true u)).1 ⟨T-a,right_mem_Icc.mpr ht.le⟩))⟫_ℝ = _
  rw [curl_reconstruction]
  exact wall_mode l hB n hu hZ he M ht u (hmode _) i

theorem modal_law (dom : Domain Ω Γ) (p : Densities c) (hφ : Inlet.Trace c φ)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) :
    ∃ (Z : Scalar Ω) (P : Coeff a T true → X Ω), HarmonicExtension c φ Z ∧
      P 0 = 0 ∧ AnalyticOnNhd ℝ P univ ∧
      (∀ u y, wallEnd p φ ν a T 0 0 u y ↔ P (weaken a T true u) = y) ∧
      ∀ (m : DirichletModes Ω) (u : space a T true) (i : m.ι),
        ⟪m.e i,curl Ω (fderiv ℝ P 0 (weaken a T true u))⟫_ℝ =
          gain ν T (m.l i) u.val * ⟪m.e i,Z⟫_ℝ := by
  have hf : MemLp (0 : ℝ → H Ω) 2 τ := MemLp.zero
  have uniq {P : Coeff a T true → X Ω} (hp : ∀ u, wallEnd p φ ν a T 0 0 u (P (weaken a T true u))) :
      ∀ u y, wallEnd p φ ν a T 0 0 u y ↔ P (weaken a T true u) = y :=
    fun u y => ⟨ForceFloor.wall_unique dom hν (ha.trans hat).le hf (hp u),fun e => e ▸ hp u⟩
  by_cases hne : ∃ y, φ y ≠ 0
  case neg =>
    have hz : φ = 0 := funext fun y => by_contra fun h => hne ⟨y,h⟩
    subst φ
    exact ⟨0,fun _ => 0,extension_zero c,rfl,fun _ _ => analyticAt_const,
      uniq (P := fun _ => 0) (pure_normal dom p hν ha hat),fun _ _ _ => by simp⟩
  let pa : GatePair := Wall.pair p hφ hne
  obtain ⟨d,hd⟩ := c.aligned_chart dom
  have hΩ := Wall.whole_wall dom
  obtain ⟨w⟩ := hΩ.harmonic_lifts hΩ.dirichlet_solver hd.oriented hd.embedded
  obtain ⟨l⟩ := w.trace_lifts hΩ hd.oriented
  obtain ⟨U,Z,hu,hZ,he,hext⟩ := extension_lift p hφ hne hd l dom

  obtain ⟨P,hz,han,hend,hmode⟩ := lifted_law l hu hZ he hν ha hat
  exact ⟨_,P,hext,hz,han,uniq (P := P) (fun u => Wall.recover p hφ hne hd (hend u)),hmode⟩

end SingleControl.Invisible

