module
public import SingleControl.Theorems.FreeCompactDelayed

/-! # The closure of the delayed velocities of an energy ball is compact in V -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.FreeCompact
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset SingleControl.FreeEvolution
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν l L T a b s d M R : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω} {Q : Set (Drive Ω T)}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- Actual endpoints of free evolutions with data in the closed energy
ball and forces in Q. The observation interval can move inside [0,T]. -/
def endpoints (l L d M : ℝ) (Q : Set (Drive Ω T)) : Set (X Ω) :=
  {z | ∃ ν ∈ Icc l L, ∃ a b : ℝ, 0 ≤ a ∧ d ≤ b-a ∧ b ≤ T ∧
    ∃ x ∈ Solenoidal Ω, ‖x‖ ≤ M ∧ ∃ f ∈ Q, ∃ F : ℝ → H Ω, ⇑f =ᵐ[τ] F ∧
    ∃ p : EnergyVelocity Ω ν (b-a) x (fun t => F (a+t)), val Ω z = p.U (b-a)}

/-- Each admissible datum has an endpoint, with the same value for every
energy solution from that datum. -/
theorem endpoint_exists (dom : Domain Ω Γ) (hl : 0 < l) (hν : ν ∈ Icc l L)
    (hd : 0 < d) (ha : 0 ≤ a) (hab : d ≤ b-a) (hb : b ≤ T)
    (hx : x ∈ Solenoidal Ω) (hm : ‖x‖ ≤ M) {f : Drive Ω T} (hf : f ∈ Q)
    (he : ⇑f =ᵐ[τ] F) :
    ∃ z ∈ endpoints l L d M Q,
      ∀ p : EnergyVelocity Ω ν (b-a) x (fun t => F (a+t)), val Ω z = p.U (b-a) := by
  have h := hl.trans_le hν.1
  have ht := hd.trans_le hab
  have hF := Planar.FreeControl.shift ((Lp.memLp f).ae_eq he) ha hb
  obtain ⟨p⟩ := dom.exists_energy_velocity ht h x hx _ hF
  have hz := p.strong_value dom (dom.strong_evolution h) hF _ (right_mem_Ioc.mpr ht)
  exact ⟨_,⟨ν,hν,a,b,ha,hab,hb,x,hx,hm,f,hf,F,he,p,hz⟩,fun q =>
    hz.trans ((p.unique q dom h hF).1 (right_mem_Icc.mpr ht.le))⟩

/-- Relative compactness in the strong phase space, uniform over a
compact viscosity interval and every delay at least d. -/
theorem compact_endpoints (dom : Domain Ω Γ) (hl : 0 < l) (hL : l ≤ L)
    (hd : d ∈ Ioc 0 T) (M : ℝ) (hq : IsCompact Q) :
    IsCompact (closure (endpoints l L d M Q)) := by
  obtain ⟨K,hK,h⟩ := compact_delay dom hl hL hd M hq
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  rintro z ⟨ν,hν,a,b,ha,hab,hb,x,_,hx,f,hf,F,he,p,hz⟩
  obtain ⟨w,hw,hw'⟩ := h hν ha hab hb hx f hf F he p
  rwa [val_injective dom.isOpen (hz.trans hw'.symm)]

end SingleControl.Theorems.FreeCompact
