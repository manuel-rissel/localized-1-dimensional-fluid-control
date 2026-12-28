module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PuncturedLattice
public import FlowAnalysis.LocalTorusForcing

@[expose] public section

/-!
# Connectedness of the genuine once-punctured quotient torus

The preimage of a torus point under the actual quotient map is exactly
its translated integer lattice.  The punctured torus is the continuous
image of the proved path-connected complement of that lattice.
-/

namespace FlowAnalysis.PuncturedTorus

open Set Periodization PuncturedLattice LocalTorusForcing TorusFourier

abbrev Plane := ℝ × ℝ

theorem toTorus_eq_iff_mem_poles (p x : Plane) :
    toTorus p = toTorus x ↔ p ∈ poles 1 x := by
  constructor
  · intro h
    have h₁ := congrFun h 0
    have h₂ := congrFun h 1
    change (p.1 : UnitAddCircle) = (x.1 : UnitAddCircle) at h₁
    change (p.2 : UnitAddCircle) = (x.2 : UnitAddCircle) at h₂
    have hz₁ : ((p.1 - x.1 : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, h₁, sub_self]
    have hz₂ : ((p.2 - x.2 : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, h₂, sub_self]
    obtain ⟨a, ha⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz₁
    obtain ⟨b, hb⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz₂
    simp only [zsmul_eq_mul, mul_one] at ha hb
    refine ⟨(a, b), ?_⟩
    apply Prod.ext
    · dsimp [shift]
      linarith
    · dsimp [shift]
      linarith
  · rintro ⟨n, rfl⟩
    exact toTorus_shift x n

theorem preimage_singleton (x : Plane) :
    toTorus ⁻¹' {toTorus x} = poles 1 x := by
  ext p
  exact toTorus_eq_iff_mem_poles p x

theorem preimage_compl_singleton (x : Plane) :
    toTorus ⁻¹' {toTorus x}ᶜ = offPoles 1 x := by
  rw [Set.preimage_compl, preimage_singleton]
  rfl

theorem image_offPoles (x : Plane) :
    toTorus '' offPoles 1 x = {toTorus x}ᶜ := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩ hq
    exact hp ((toTorus_eq_iff_mem_poles p x).mp hq)
  · intro hq
    obtain ⟨p, rfl⟩ := toTorus_surjective q
    exact ⟨p, fun hp => hq ((toTorus_eq_iff_mem_poles p x).mpr hp), rfl⟩

/-- The geometric domain used by the Green-kernel continuation argument
is path connected for every actual point of the quotient torus. -/
theorem punctured_isPathConnected (q : Torus) : IsPathConnected ({q}ᶜ : Set Torus) := by
  obtain ⟨x, rfl⟩ := toTorus_surjective q
  rw [← image_offPoles]
  exact (offPoles_isPathConnected 1 x).image toTorus_continuous

theorem punctured_isConnected (q : Torus) : IsConnected ({q}ᶜ : Set Torus) :=
  (punctured_isPathConnected q).isConnected

theorem punctured_isPreconnected (q : Torus) : IsPreconnected ({q}ᶜ : Set Torus) :=
  (punctured_isConnected q).isPreconnected

end FlowAnalysis.PuncturedTorus
