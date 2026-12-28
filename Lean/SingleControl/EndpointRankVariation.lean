module
public import SingleControl.EndpointRankSignal
public import SingleControl.EndpointRankFamilies

/-! # Local variation for analytic solutions of the lifted vorticity equation -/

@[expose] public noncomputable section
namespace SingleControl.EndpointRank
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial

variable {Ω Γ : Set Plane} {a T ν : ℝ} {wall : Bool} {m : ℕ}
  {R : space a T wall → X Ω → Prop} {dom : Domain Ω Γ}

/-- Corollary on local variation. The endpoint is defined uniquely for
every smooth control. Its observation has a Fréchet derivative, and
the same directions give a basis on an open dense set. -/
def Variation (R : space a T wall → X Ω → Prop)
    (L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ P : space a T wall → X Ω, (∀ u x, R u x ↔ P u = x) ∧
    Differentiable ℝ (L ∘ P) ∧
    ∃ (d : Fin m → space a T wall) (U : Set (space a T wall)), IsOpen U ∧ Dense U ∧
      ∀ u ∈ U, ∃ v : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)),
        ∀ j, v j = fderiv ℝ (L ∘ P) u (d j)

/-- A unique endpoint with a real analytic realization in the first-jet norm. -/
theorem variation (h : Steering (A := Coeff a T wall) (weaken a T wall) R)
    (unique : ∀ u x y, R u x → R u y → x = y)
    {P : Coeff a T wall → X Ω} (han : AnalyticOnNhd ℝ P univ)
    (hp : ∀ u, R u (P (weaken a T wall u)))
    (L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin m)) (hL : Function.Surjective L) :
    Variation R L := by
  have he (u : space a T wall) (x : X Ω) : R u x ↔ P (weaken a T wall u) = x :=
    ⟨unique u _ x (hp u),fun eq => eq ▸ hp u⟩
  have ha : AnalyticOnNhd ℝ (L ∘ P) univ := fun x hx =>
    (L.analyticAt _).comp (han x hx)
  exact ⟨P ∘ weaken a T wall, he, of_steering (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (A := Coeff a T wall) (weaken_surjective a T wall) h L hL ha
    (fun u x hx => congrArg L ((he u x).mp hx))⟩

/-- One regular prefix suffices for the entire control space. The drift and
forcing are allowed to depend analytically on both the controls and their slopes. -/
theorem realization (p : Products dom) (hν : 0 < ν) (ht : 0 < T-a) (v : X Ω)
    {D : Coeff a T wall → Drift Ω (T-a)} {G : Coeff a T wall → Flux Ω (T-a)}
    (hd : AnalyticOnNhd ℝ D univ) (hg : AnalyticOnNhd ℝ G univ)
    (run : ∀ u : space a T wall, ∃ s : State Ω (T-a),
      Evolves p ht ν (curl Ω v) (D (weaken a T wall u)) (G (weaken a T wall u)) s ∧
      R u (velocity dom ht s)) :
    ∃ P : Coeff a T wall → X Ω, AnalyticOnNhd ℝ P univ ∧
      ∀ u, R u (P (weaken a T wall u)) := by
  choose j hj using weaken_surjective a T wall
  choose s hs hr using run
  have hu (z : Coeff a T wall) :
      Evolves p ht ν (curl Ω v) (D z) (G z) (s (j z)) := by
    simpa only [hj] using hs (j z)
  have ha := evolution_analytic p ht hν hd hg hu
  refine ⟨fun z => velocity dom ht (s (j z)), fun z hz =>
    ((velocity dom ht).analyticAt _).comp (ha z hz),fun u => ?_⟩
  change R u (velocity dom ht (s (j (weaken a T wall u))))
  rw [show j (weaken a T wall u) = u from weaken_injective a T wall (hj _)]
  exact hr u

end SingleControl.EndpointRank
