module
public import SingleControl.Theorems.JointLimitTrace
public import SingleControl.ClockTrial

/-! # The combined perturbation lies in the inlet cone -/

@[expose] public noncomputable section
namespace SingleControl.Clock
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open scoped ContDiff


variable {T a b h ρ R s t x κ γ : ℝ} {n : ℕ} {i j : Fin n}
  {σ : Fin n → Pulse.Slot} {f χ : ℝ → ℝ}
  {K : Type} [TopologicalSpace K] {A : K → ℝ → ℝ} {I : Set ℝ}

open SingleControl.Signed (driftTrain wallTrain gamma gamma_smooth gamma_supported)
variable {d M : ℝ} {w : ℝ → ℝ} {am : Fin n → ℝ} {q : Pulse.Slot}
open Planar.ArcControl SingleControl.JointWall
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {φ : ℝ → ℝ} {q₀ q₁ : Cone.Rough.BoundaryData c}
  {g₀ g₁ g' : Signals c T} {L : Type} [TopologicalSpace L]
  {D : K → ℝ → ℝ}

open SingleControl.Mesh
variable {walls : Fin n → Cone.Rough.BoundaryData c} {shape : Fin n → ℝ → ℝ}
  {laws : K → Fin n → Cone.Rough.BoundaryData c} {masks : K → Fin n → ℝ → ℝ}

def addition (w : ℝ → ℝ) (σ : Fin n → Pulse.Slot)
    (walls : Fin n → Cone.Rough.BoundaryData c) :=
  slotWall (wallTrain w σ (fun _ => 1)) walls

theorem addition_zero (ht : t ∉ cover w σ) (walls : Fin n → Cone.Rough.BoundaryData c) :
    addition w σ walls t = 0 := by
  unfold addition slotWall
  apply Finset.sum_eq_zero
  intro i _
  have hi : gamma w (σ i).stop (σ i).r t = 0 :=
    by_contra fun h => ht (mem_iUnion.mpr ⟨i,subset_tsupport _ h⟩)
  change (1 * gamma w (σ i).stop (σ i).r t) • walls i = 0
  rw [hi,mul_zero,zero_smul]

theorem addition_continuous (hw : Calibration.Preparation w)
    (hd : ∀ i, Continuous (fun k => laws k i)) (σ : Fin n → Pulse.Slot) :
    Continuous (fun z : K × ℝ => addition w σ (laws z.1) z.2) := by
  unfold addition slotWall
  exact continuous_finsetSum _ fun i _ =>
    ((Signed.wall_train_smooth hw.smooth σ _ i).continuous.comp continuous_snd).smul
      ((hd i).comp continuous_fst)

theorem addition_trace (w : ℝ → ℝ) (σ : Fin n → Pulse.Slot)
    (h₁ : ∀ i, ⇑(walls i) =ᵐ[Cone.Inlet.ds c] fun y => φ y * shape i (p.u y)) (t : ℝ) :
    ⇑(addition w σ walls t) =ᵐ[Cone.Inlet.ds c]
      fun y => φ y * extra w σ (fun i => shape i (p.u y)) t := by
  let c₁ := wallTrain w σ (fun _ => 1)
  have ha : ∀ᵐ y ∂Cone.Inlet.ds c, ∀ i, (c₁ i t • walls i) y =
      c₁ i t * (φ y * shape i (p.u y)) := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [Lp.coeFn_smul (c₁ i t) (walls i),h₁ i] with y hy h
    simp only [hy,Pi.smul_apply,smul_eq_mul,h]
  unfold addition slotWall
  filter_upwards [ha,Lp.coeFn_finsetSum Finset.univ (fun i => c₁ i t • walls i)] with y h hy
  simp only [← show c₁ = wallTrain w σ (fun _ => 1) from rfl,hy,Finset.sum_apply,h,
    extra,Mesh.total,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change 1 * gamma w (σ i).stop (σ i).r t * (φ y * shape i (p.u y)) =
    φ y * (shape i (p.u y) * gamma w (σ i).stop (σ i).r t)
  ring

theorem slot_direction (hφ : Inlet.Trace c φ) (hχ : ∀ i, Measurable (shape i))
    (h₀ : ⇑q₀ =ᵐ[Cone.Inlet.ds c] φ)
    (h₁ : ∀ i, ⇑(walls i) =ᵐ[Cone.Inlet.ds c] fun y => φ y * shape i (p.u y))
    (hw : Calibration.Preparation w) (ha : ∀ i x, |shape i x| ≤ 1) (t : ℝ) :
    (-normalShift w σ t) • q₀ + addition w σ walls t ∈ (Cone.Inlet.directions p φ).carrier := by
  apply (Cone.Inlet.mem p hφ _).mpr
  refine ⟨fun x => -normalShift w σ t + extra w σ (fun i => shape i x) t,?_,?_,?_⟩
  · exact measurable_const.add (Finset.measurable_sum Finset.univ fun i _ =>
      (hχ i).mul (measurable_const (a := gamma w (σ i).stop (σ i).r t)))
  · intro x
    simpa only [mul_one] using extra_nonneg (σ := σ) (x := 1) (am := fun i => shape i x)
      hw (fun i => by simpa only [mul_one] using ha i x) t
  filter_upwards [Lp.coeFn_add ((-normalShift w σ t) • q₀) (addition w σ walls t),
    Lp.coeFn_smul (-normalShift w σ t) q₀,h₀,addition_trace w σ h₁ t]
    with y he hr hp hq
  simp only [he,Pi.add_apply,hr,Pi.smul_apply,hp,hq,smul_eq_mul]
  ring

end SingleControl.Clock
