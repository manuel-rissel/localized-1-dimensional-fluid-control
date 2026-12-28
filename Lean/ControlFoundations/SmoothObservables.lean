module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PeriodicData
public import ControlFoundations.EnergyRegistry
public import ControlFoundations.Momentum

/-!
# Scalar coefficients and the force as an L² field

The physical statement writes a control as one vector function of time;
the formulation with prescribed forcing writes it as a tuple of scalar
functions. The coefficients, the spatial profiles and the resulting L²
force agree under this change of notation.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SmoothObservables

open Set MeasureTheory Registry

theorem admissible {T : ℝ} {c : ℝ → Fin 2 → ℝ}
    (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hs : tsupport c ⊆ Ioo 0 T) :
    Registry.Admissible T (fun i t => c t i) := by
  intro i
  have hi : tsupport (fun t => c t i) ⊆ tsupport c := by
    apply closure_mono
    intro t ht
    exact fun h => ht (congrFun h i)
  have hsub := hi.trans hs
  exact ⟨contDiff_pi.mp hc i, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (hsub.trans Ioo_subset_Icc_self), hsub⟩

theorem admissible_of_solution {ν T : ℝ} {g : Fin 2 → C(Torus, Plane)}
    {c : ℝ → Fin 2 → ℝ} {u₀ : L2}
    (w : EnergyRegistry.ControlledSolution ν T g c u₀) :
    Registry.Admissible T (fun i t => c t i) :=
  admissible w.smooth_control w.control_support

theorem profiles {ω : Set Torus} {g : Fin 2 → C(Torus, Plane)}
    (hs : ∀ i, EnergyRegistry.IsSmooth (g i))
    (ht : ∀ i, tsupport (g i) ⊆ ω)
    (hk : ∀ i, HasCompactSupport (g i))
    (hd : ∀ i x, EnergyRegistry.divergence (EnergyRegistry.lift (g i)) x = 0)
    (hm : ∀ i, (∫ q, g i q ∂EnergyRegistry.haar) = 0) :
    Registry.Profiles ω g :=
  ⟨hs,ht,hk,hd,hm⟩

theorem toL2_add (u v : C(Torus, Plane)) :
    Registry.toL2 (u + v) = Registry.toL2 u + Registry.toL2 v := by
  ext1 i
  apply Lp.ext
  filter_upwards [Momentum.toL2_component_ae (u+v) i, Momentum.toL2_component_ae u i,
    Momentum.toL2_component_ae v i, Lp.coeFn_add (toL2 u i) (toL2 v i)] with q huv hu hv h
  change toL2 (u+v) i q = (toL2 u i + toL2 v i) q
  rw [huv,h,Pi.add_apply,hu,hv]
  fin_cases i <;> simp [component]

theorem toL2_smul (a : ℝ) (u : C(Torus, Plane)) :
    Registry.toL2 (a • u) = a • Registry.toL2 u := by
  ext1 i
  apply Lp.ext
  filter_upwards [Momentum.toL2_component_ae (a • u) i, Momentum.toL2_component_ae u i,
    Lp.coeFn_smul a (toL2 u i)] with q hau hu h
  change toL2 (a • u) i q = (a • toL2 u i) q
  rw [hau,h,Pi.smul_apply,hu]
  fin_cases i <;> simp [component,Complex.real_smul]

/-- The physical linear combination represents precisely the L² force. -/
theorem forcing_eq (g : Fin 2 → C(Torus, Plane)) (c : ℝ → Fin 2 → ℝ) (t : ℝ) :
    EnergyRegistry.toL2 (EnergyRegistry.forcing g c t) =
      Registry.forcing g (fun i s => c s i) t := by
  change toL2 (∑ i, c t i • g i) = ∑ i, c t i • toL2 (g i)
  rw [Fin.sum_univ_two,Fin.sum_univ_two,toL2_add,toL2_smul,toL2_smul]

theorem totalForce_zero (g : Fin 2 → C(Torus, Plane)) (c : ℝ → Fin 2 → ℝ) (t : ℝ) :
    Registry.totalForce 0 g (fun i s => c s i) t =
      EnergyRegistry.toL2 (EnergyRegistry.forcing g c t) := by
  rw [Registry.totalForce, Pi.zero_apply, zero_add, forcing_eq]

theorem power_eq (g : Fin 2 → C(Torus, Plane)) (c : ℝ → Fin 2 → ℝ) (t : ℝ) (v : L2) :
    EnergyRegistry.power (EnergyRegistry.forcing g c t) v =
      period^2 * (2 * pairing (Registry.forcing g (fun i s => c s i) t) v) := by
  unfold EnergyRegistry.power
  rw [forcing_eq]
  rfl

/-- A single choice of profiles and coefficients satisfies the physical
formulation and gives the same admissible force in the L² formulation. -/
theorem controls_of_energy_statement {ω : Set Torus} (h : EnergyRegistry.PairControllability ω) :
    ∃ g : Fin 2 → C(Torus, Plane), Registry.Profiles ω g ∧
      ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ u₀ u₁ : L2,
        Velocity u₀ → Velocity u₁ → mean u₀ = mean u₁ → ∀ ε : ℝ, 0 < ε →
        ∃ c : Fin 2 → ℝ → ℝ, Registry.Admissible T c ∧
          ∃ w : EnergyRegistry.ControlledSolution ν T g (fun t i => c i t) u₀,
            (∀ t, EnergyRegistry.toL2 (EnergyRegistry.forcing g (fun s i => c i s) t) =
              Registry.totalForce 0 g c t) ∧
            (∀ t q, q ∉ ω → EnergyRegistry.forcing g (fun s i => c i s) t q = 0) ∧
            ordinaryL2Norm ((show L2 from w.state T) - u₁) < ε := by
  obtain ⟨g,hs,ht,hk,hd,hm,hcontrol⟩ := h
  refine ⟨g,profiles hs ht hk hd hm,?_⟩
  intro ν T hν hT u₀ u₁ h₀ h₁ hmean ε hε
  obtain ⟨c,w,hout,hclose⟩ := hcontrol ν hν u₀ u₁ h₀.1 h₀.2 h₁.1 h₁.2 hmean T ε hT hε
  exact ⟨fun i t => c t i,admissible_of_solution w,w,
    fun t => (totalForce_zero g c t).symm,hout,hclose⟩

end ControlFoundations.SmoothObservables
