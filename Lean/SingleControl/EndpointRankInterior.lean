module
public import SingleControl.EndpointRankVariation

/-! # Local variation for the interior force -/

@[expose] public noncomputable section
namespace SingleControl.EndpointRank
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior

variable {Ω Γ ω₀ : Set Plane} {a T ν r : ℝ} {x : H Ω} {F : ℝ → H Ω} {z : Plane}
  {m : ℕ}

theorem forced_unique (dom : Domain Ω Γ) (hT : 0 < T) {y v : X Ω}
    (hy : Interior.Solves Ω ν T x F y) (hv : Interior.Solves Ω ν T x F v) : y = v := by
  obtain ⟨e,he,_,_,uniq⟩ := hy
  obtain ⟨f,hf,_⟩ := hv
  exact val_injective dom.isOpen (he.symm.trans (((uniq f).1
    (right_mem_Icc.mpr hT.le)).trans hf))

/-- Force on the translated time interval. -/
def interiorForce (ht : 0 < T-a) (W : H Ω) (G : Flux Ω (T-a))
    (u : Coeff a T false) : Flux Ω (T-a) :=
  G + multiple ht W (signal a T false u)

theorem interiorForce_analytic (ht : 0 < T-a) (W : H Ω) (G : Flux Ω (T-a)) :
    AnalyticOnNhd ℝ (interiorForce ht W G) univ :=
  fun u _ => analyticAt_const.add (((multiple ht W).analyticAt _).comp
    (signal_analytic u))

theorem interiorForce_ae (ht : 0 < T-a) (W : H Ω)
    (hf : MemLp (fun t => F (a+t)) 2 (volume.restrict (Icc 0 (T-a))))
    (u : space a T false) :
    ⇑(interiorForce ht W (hf.toLp _) (weaken a T false u))
      =ᵐ[volume.restrict (Icc 0 (T-a))] fun t => load F W u.val (a+t) := by
  let z := signal a T false (weaken a T false u)
  filter_upwards [Lp.coeFn_add (hf.toLp _) (multiple ht W z),hf.coeFn_toLp,
    multiple_ae ht W z,ae_restrict_mem measurableSet_Icc] with t h hF hm hmem
  exact h.trans (congrArg₂ (· + ·) hF (hm hmem))

/-- One fixed prefix, followed by an analytic family of strong trajectories.
This part holds for any spatial force in L². -/
theorem interior_analytic (dom : Domain Ω Γ) (W : H Ω)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) (hx : x ∈ Solenoidal Ω)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T))) :
    ∃ P : Coeff a T false → X Ω, AnalyticOnNhd ℝ P univ ∧
      ∀ u : space a T false, Interior.Solves Ω ν T x (load F W u.val)
        (P (weaken a T false u)) := by
  have hf₀ := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hat.le))
  obtain ⟨e⟩ := dom.exists_energy_velocity ha hν x hx F hf₀
  let v := strongValue Ω (e.U a)
  have hv : val Ω v = e.U a := e.strong_value dom (dom.strong_evolution hν) hf₀ a ⟨ha,le_rfl⟩
  have ht := sub_pos.mpr hat
  have hF := Planar.FreeControl.shift hf ha.le le_rfl
  obtain ⟨p⟩ := products dom
  let J := interiorForce ht W (hF.toLp _)
  have hj : AnalyticOnNhd ℝ (rotate Ω (T-a) ∘ J) univ := fun c hc =>
    ((rotate Ω (T-a)).analyticAt _).comp (interiorForce_analytic ht W _ c hc)
  apply realization (wall := false) (R := fun u => Interior.Solves Ω ν T x (load F W u.val))
    (D := fun _ => 0) p hν ht v (fun _ _ => analyticAt_const) hj
  intro u
  have hp : Pulse T u.val :=
    ⟨u.val.contDiff,u.val.hasCompactSupport,u.property.1.trans (Ioo_subset_Ioo ha.le le_rfl)⟩
  have hg := load_mem hp hf W
  have he : EqOn (load F W u.val) F (Icc 0 a) := by
    intro t h
    have hz : u.val t = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => h.2.not_gt (u.property.1 ht).1)
    simp [load,hz]
  have hg' := Planar.FreeControl.shift hg ha.le le_rfl
  obtain ⟨s⟩ := dom.exists_energy_velocity ht hν (val Ω v) (val_mem Ω v) _ hg'
  obtain ⟨q⟩ := dom.strong_evolution hν _ ht v _ hg' s
  exact ⟨path q,forced_evolves p ht q (interiorForce_ae ht W hF u),
    Interior.joining dom hν ha hat hx hf₀ hg he e hv ⟨s,(velocity_val dom ht q).symm⟩⟩

/-- The interior case of the corollary on local variation of terminal values. -/
theorem interior_variation (d : Interior.SmoothDomain Ω) (hsub : ω₀ ⊆ Ω)
    (hr : 0 < r) (hω : Interior.ClosedDisk z (3*r) ⊆ ω₀)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) (hx : Interior.Orthogonal Ω x)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin m)) (hL : Function.Surjective L) :
    Variation (interiorEnd Ω hr z ν a T x F) L := by
  have hs := interior_steering d hsub hr hω hν ha hat hx hf
  rw [restrict_Ioo_eq_restrict_Icc] at hf
  obtain ⟨P,hP,h⟩ := interior_analytic d.wall (Interior.field Ω hr z)
    hν ha hat ((Interior.orthogonal_iff d x).mp hx) hf
  exact variation hs (fun _ _ _ => forced_unique d.wall (ha.trans hat)) hP h L hL

end SingleControl.EndpointRank
