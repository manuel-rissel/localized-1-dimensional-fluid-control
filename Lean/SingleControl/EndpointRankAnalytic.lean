module
public import SingleControl.EndpointRankMultipliers
public import SingleControl.EndpointRankQuadratic

/-! # Analytic dependence of the homogeneous vorticity equation

The nonlinear flux is a bilinear function of the continuous vorticity
and its square-integrable Dirichlet gradient. We eliminate the heat
equation in favour of its flux and invert on the Bochner space.
-/

@[expose] public noncomputable section
namespace SingleControl.EndpointRank
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {Ω Γ : Set Plane} {ν T : ℝ} {x : Scalar Ω}
  {dom : Domain Ω Γ} {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The weak equation with a prescribed affine correction D(t)z(t)+G(t)
to the vorticity flux. -/
def Evolves (p : Products dom) (hT : 0 < T) (ν : ℝ) (x : Scalar Ω)
    (D : Drift Ω T) (G : Flux Ω T) (s : State Ω T) : Prop :=
  ∃ F : Flux Ω T, Heat ν x F s ∧ F - act hT (D + lift T p.M s.2) s.1 = G

theorem heat_affine {S : Flux Ω T →L[ℝ] State Ω T} (hS : ∀ F, Heat ν 0 F (S F))
    {s : State Ω T} (hs : Heat ν x 0 s) (F : Flux Ω T) : Heat ν x F (s + S F) := by
  simpa using hs.add (hS F)

theorem heat_initial (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T) (x : Scalar Ω) :
    ∃ s : State Ω T, Heat ν x 0 s := by
  obtain ⟨p⟩ := dom.heat hν hT x (0 : Flux Ω T) (Lp.memLp _)
  exact ⟨readHeat p,p,rfl⟩

section
variable (p : Products dom) (hT : 0 < T) {S : Flux Ω T →L[ℝ] State Ω T}
  {s : State Ω T} (hS : ∀ F, Heat ν 0 F (S F)) (hs : Heat ν x 0 s)

def values (S : Flux Ω T →L[ℝ] State Ω T) : Flux Ω T →L[ℝ] Curl Ω T :=
  (ContinuousLinearMap.fst ℝ _ _).comp S

def gradients (p : Products dom) (S : Flux Ω T →L[ℝ] State Ω T) : Flux Ω T →L[ℝ] Drift Ω T :=
  (lift T p.M).comp ((ContinuousLinearMap.snd ℝ _ _).comp S)

theorem values_apply (S : Flux Ω T →L[ℝ] State Ω T) (f : Flux Ω T) :
    values S f = (S f).1 := rfl

theorem gradients_apply (p : Products dom) (S : Flux Ω T →L[ℝ] State Ω T) (f : Flux Ω T) :
    gradients p S f = lift T p.M (S f).2 := rfl

theorem shifted_values (s : State Ω T) (S : Flux Ω T →L[ℝ] State Ω T) (f : Flux Ω T) :
    s.1 + values S f = (s + S f).1 := rfl

theorem shifted_gradients (p : Products dom) (s : State Ω T)
    (S : Flux Ω T →L[ℝ] State Ω T) (f : Flux Ω T) (D : Drift Ω T) :
    D + lift T p.M s.2 + gradients p S f = D + lift T p.M (s + S f).2 := by
  exact (add_assoc _ _ _).trans (congrArg (D + ·)
    ((congrArg (lift T p.M s.2 + ·) (gradients_apply p S f)).trans
      (map_add (lift T p.M) s.2 (S f).2).symm))

theorem act_congr {P Q : Drift Ω T} {V W : Curl Ω T} (hp : P = Q) (hv : V = W) :
    act hT P V = act hT Q W :=
  congrArg₂ (fun (m : Drift Ω T) (v : Curl Ω T) => act hT m v) hp hv

include hS hs in
theorem heat_cross (f g : Flux Ω T) :
    act hT (gradients p S f) (s.1 + values S g) =
      act hT (lift T p.N (s + S g).2) (values S f) := by
  exact (act_congr hT (gradients_apply p S f) (shifted_values s S g)).trans
    ((p.exchange hT (hS f) (heat_affine hS hs g)).trans
      (act_congr hT rfl (values_apply S f).symm))

theorem heat_quadratic {D : Drift Ω T} {F J : Flux Ω T} {u : State Ω T}
    (hu : u = s + S F) (he : F - act hT (D + lift T p.M u.2) u.1 = J) :
    quadratic (act hT) (gradients p S) (values S) s.1 (D + lift T p.M s.2) F = J := by
  subst u
  exact (congrArg (F - ·) (act_congr hT (shifted_gradients p s S F D)
    (shifted_values s S F))).trans he

include hS hs in
theorem force_analytic (hν : 0 < ν)
    {D : A → Drift Ω T} {G F : A → Flux Ω T}
    (hd : AnalyticOnNhd ℝ D univ) (hg : AnalyticOnNhd ℝ G univ)
    (he : ∀ a, quadratic (act hT) (gradients p S) (values S) s.1
       (D a + lift T p.M s.2) (F a) = G a) : AnalyticOnNhd ℝ F univ := by
  have inv (a : Drift Ω T) :
      Function.Bijective (ContinuousLinearMap.id ℝ (Flux Ω T) - (act hT a).comp (values S)) :=
    linearized_bijective dom hν hT hS a
  have ha : AnalyticOnNhd ℝ (fun a => D a + lift T p.M s.2) univ :=
    fun a h => (hd a h).add analyticAt_const
  exact quadratic_dependence (act hT) (gradients p S) (values S) s.1
    (N := fun f => lift T p.N (s + S f).2) (heat_cross p hT hS hs) inv ha hg he

end

/-- The state solving the nonlinear parabolic equation depends analytically
on every analytic family of forcings and time-dependent bounded drifts.
No bound on the size of the controls or the viscosity is needed. -/
theorem evolution_analytic (p : Products dom) (hT : 0 < T) (hν : 0 < ν)
    {D : A → Drift Ω T} {G : A → Flux Ω T} {u : A → State Ω T}
    (hd : AnalyticOnNhd ℝ D univ) (hg : AnalyticOnNhd ℝ G univ)
    (hu : ∀ a, Evolves p hT ν x (D a) (G a) (u a)) :
    AnalyticOnNhd ℝ u univ := by
  obtain ⟨S,hS⟩ := heat_solver dom hν hT
  obtain ⟨s,hs⟩ := heat_initial dom hν hT x
  choose F hf he using hu
  have hstate (a : A) : u a = s + S (F a) := (hf a).unique (heat_affine hS hs _) hν
  have hF := force_analytic p hT hS hs hν hd hg
    (fun a => heat_quadratic p hT (hstate a) (he a))
  rw [show u = fun a => s + S (F a) from funext hstate]
  exact fun a h => analyticAt_const.add ((S.analyticAt _).comp (hF a h))

end SingleControl.EndpointRank
