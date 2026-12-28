module
public import SingleControl.MeshRegularRead

/-! # The wall load with a different spatial profile at each pulse -/

@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d s e w η ε : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

open SingleControl.Pulse.Cartesian hiding recover
open scoped InnerProductSpace
variable {R : ℝ} {l : VelocityInterpolation Ω R}
  {M : ℝ → Scalar Ω →L[ℝ] H Ω} {P : V Ω T →L[ℝ] Load Ω T}
  {u v : ℝ → X Ω} {U W : ℝ → H Ω} {D₀ : Load Ω T} {y : H Ω}

open SingleControl.Pulse.Cartesian.SlotEnergy
variable {r : Fin n → Scalar Ω} {i : Fin n}
  {σ : Fin n → Pulse.Slot} {γ h Δ : ℝ} {D₁ : Fin n → ℝ → Scalar Ω}
variable {A₀ A₁ : ℝ → ℝ} {ζ₀ ζ₁ : Plane → ℝ}
variable {g₀ : Signals c T} {q₀ : Cone.Rough.BoundaryData c} {q₁ : Fin n → Cone.Rough.BoundaryData c}
  {b₁ : Fin n → ℝ → ℝ} {L₁ : Fin n → ℝ → H Ω}

open SingleControl.Cone.Passive (pairing)

def slotWall (b₁ : Fin n → ℝ → ℝ) (q₁ : Fin n → Cone.Rough.BoundaryData c) (t : ℝ) :=
  ∑ j, b₁ j t • q₁ j

theorem slotWall_inside (hb : InSlots σ b₁) (hp : Pulse.Packed T Δ σ)
    {t : ℝ} (ht : t ∈ (σ i).window) :
    slotWall b₁ q₁ t = b₁ i t • q₁ i := by
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => ?_)
  have hz : b₁ j t = 0 := Function.notMem_support.mp fun hn =>
    Set.disjoint_left.mp (hp.separated hj) (hb j hn) ht
  rw [hz,zero_smul]

theorem Prior.wall_eq (hp : Prior σ i s d) (hb : InSlots σ b₁)
    {t : ℝ} (ht : t ∈ Icc s (σ i).stop) :
    slotWall b₁ q₁ t = b₁ i t • q₁ i := by
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => ?_)
  have hz : b₁ j t = 0 := by
    by_contra hn
    have h' := hb j hn
    rcases lt_or_gt_of_ne hj with h|h
    · exact h'.2.not_ge ((hp.before j h).trans ht.1)
    exact h'.1.not_ge (ht.2.trans (hp.after j h))
  rw [hz,zero_smul]

theorem slot_local_trace (hs : ∀ i, (σ i).stop ≤ T)
    (hb : InSlots σ b₁)
    (hg : ∀ᵐ t ∂time T, g t = A₀ t • q₀ + slotWall b₁ q₁ t)
    (h₀ : ⇑q₀ =ᵐ[Cone.Inlet.ds c] ζ₀ ∘ c.ξ) (i : Fin n)
    (h₁ : ⇑(q₁ i) =ᵐ[Cone.Inlet.ds c] ζ₁ ∘ c.ξ) :
    OnPair c g σ i d ζ₀ ζ₁ A₀ (b₁ i) := by
  intro s hp
  have hi : Icc s (σ i).stop ⊆ Icc 0 T := Icc_subset_Icc hp.nonneg (hs i)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hi hg,ae_restrict_mem measurableSet_Icc]
    with t ht ht'
  rw [ht,hp.wall_eq hb ht']
  filter_upwards [Lp.coeFn_add (A₀ t • q₀) (b₁ i t • q₁ i),Lp.coeFn_smul (A₀ t) q₀,
    Lp.coeFn_smul (b₁ i t) (q₁ i),h₀,h₁] with y h' h'' h''' h₀' h₁'
  simp only [h',Pi.add_apply,h'',h''',Pi.smul_apply,h₀',h₁',Function.comp_apply,smul_eq_mul]

theorem slot_train_trace (hp : Pulse.Packed T Δ σ) (hb : InSlots σ b₁)
    (ht : ∀ i, ∀ t ∈ Flux.times (σ i).stop (σ i).r,
      TracePair (D₁ i t) (L₁ i t) (b₁ i t • pairing dom (q₁ i))) :
    ∀ᵐ t ∂time T, TracePair (active σ D₁ t) (pulseField σ L₁ t)
      (pairing dom (slotWall b₁ q₁ t)) := by
  filter_upwards [open_windows σ T] with t he
  by_cases hw : ∃ i, t ∈ (σ i).window
  · obtain ⟨i,hi⟩ := hw
    rw [active_during hp hi,field_inside hp hi he,slotWall_inside hb hp hi]
    have ht' := ht i t ((he i).mpr hi)
    intro w
    exact (ht' w).trans (real_inner_smul_left _ _ _).symm
  push Not at hw
  have hz : slotWall b₁ q₁ t = 0 := Finset.sum_eq_zero fun j _ => by
    rw [Function.notMem_support.mp (show t ∉ Function.support (b₁ j)
      from fun hn => hw j (hb j hn)),zero_smul]
  rw [active_off hw,field_outside hw he,hz]
  intro w
  simp [Cone.Passive.pairing]

private theorem cancel_slot {a b c : ℝ} (d : ℝ) (h : a = b + c) :
    d + a - (d + b) = c := by rw [h,← add_assoc,add_sub_cancel_left]

theorem slot_difference (dom : Domain Ω Γ) (f : Drive Ω T)
    (hg : ∀ᵐ t ∂time T, g t = g₀ t + slotWall b₁ q₁ t) :
    ∀ᵐ t ∂time T, ∀ w, wallLoad dom 1 f g t w - wallLoad dom 1 f g₀ t w =
      pairing dom (slotWall b₁ q₁ t) w := by
  filter_upwards [wall_pair dom f g,wall_pair dom f g₀,hg] with t ha hb he
  intro w
  refine (congrArg₂ (fun a b : ℝ => a-b) (ha w) (hb w)).trans ?_
  have hp : pairing dom (g t) w = pairing dom (g₀ t) w + pairing dom (slotWall b₁ q₁ t) w := by
    simp only [Cone.Passive.pairing,he,inner_add_left]
  exact cancel_slot (body Ω T f t w) hp

theorem slot_train_load (hp : Pulse.Packed T Δ σ) (hb : InSlots σ b₁)
    (ht : ∀ i, ∀ t ∈ Flux.times (σ i).stop (σ i).r,
      TracePair (D₁ i t) (L₁ i t) (b₁ i t • pairing dom (q₁ i)))
    (hg : ∀ᵐ t ∂time T, g t = g₀ t + slotWall b₁ q₁ t) (f : Drive Ω T) :
    ∀ᵐ t ∂time T, TracePair (active σ D₁ t) (pulseField σ L₁ t)
      (fun w => wallLoad dom 1 f g t w - wallLoad dom 1 f g₀ t w) := by
  filter_upwards [slot_train_trace hp hb ht,slot_difference dom f hg] with t ha he
  exact fun w => (ha w).trans (he w).symm

end SingleControl.Mesh
