module
public import SingleControl.PeriodicExtraFormula
public import SingleControl.PeriodicExtraModes
public import SingleControl.PeriodicExtraLocal

/-! # The prescribed mean and exact finite Fourier observations -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicExtra
open Set MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.SobolevObservations (forget)
open ControlFoundations.ActuatorFormula (radius)
open Planar.Periodic (V)
open scoped ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

/-- Any weakly solenoidal L² field localized in the closed chart has
zero mean. This includes fields touching the whole boundary of the disk. -/
theorem disk_mean {z : Plane} {r : ℝ} (hr : 0 ≤ r)
    (hi : InjOn toTorus {x : Plane | radius (x-z) ≤ r}) {U : L2}
    (hU : IsWeaklySolenoidal U)
    (hs : ∀ i : Fin 2, ∀ᵐ q ∂haar, U i q ≠ 0 → q ∈ Periodic.Disk z r) :
    mean U = 0 := by
  apply chart_mean (z := z) hr (chart_size hi) hU
  intro i
  filter_upwards [hs i] with q hq
  intro h
  obtain ⟨x,hx,rfl⟩ := hq h
  exact ⟨z+x,by rw [add_sub_cancel_left]; exact (Periodic.norm_le_radius x).trans hx,rfl⟩

theorem Physical.invisible {e : ℂ ≃ₗᵢ[ℝ] ℂ} {W : C(Torus, Plane)} {z : Plane} {a : ℝ}
    (hw : Physical e W z a) : mean (toL2 W) = 0 ∧ coeff (toL2 W) 0 = 0 := by
  have hm : mean (toL2 W) = 0 := by
    funext i
    rw [Momentum.mean_toL2,hw.mean_zero]
    fin_cases i <;> simp [component]
  exact ⟨hm,(zeroth _).trans hm⟩

/-- The scalar signal simultaneously sets both components, including their
real and imaginary parts, on any finite set of frequencies. No independence
or symmetry of the requested coefficients is needed. -/
theorem fourier_terminal {W : C(Torus, Plane)} (hc : Periodic.Controls W)
    {ν T b ε : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (hT : b < T) (hε : 0 < ε)
    {r : ℕ} {f : ℝ → L2} (hf : MemL2Hs (max 1 r - 1) T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    {x : L2} (hx : Velocity x) (v : V r)
    (hm : mean (forget r v.val) = mean x + (∫ t in (0:ℝ)..T, mean (f t)))
    (S : Finset (ℤ × ℤ)) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ u : ℝ → L2, Periodic.StrongSolution ν T r x (fun t => f t + α t • toL2 W) u ∧
        (∀ t ∈ Icc 0 T, mean (u t) = mean x + ∫ s in (0:ℝ)..t, mean (f s)) ∧
        ∃ y : V r, forget r y.val = u T ∧ hsNorm r (u T - forget r v.val) < ε ∧
          ∀ k ∈ S, coeff (u T) k = coeff (forget r v.val) k := by
  let L := ((modes S).comp (forget r)).domRestrict (V r)
  obtain ⟨α,ha,hk,hs,u,hu,hmean,y,hy,he,hL⟩ :=
    hc ν T b ε hν hb hT hε r _ f hf hr x hx v hm L
  refine ⟨α,ha,hk,hs,u,hu,hmean,y,hy,he,?_⟩
  rw [← hy]
  exact modes_eq_iff.mp hL

end SingleControl.PeriodicExtra
