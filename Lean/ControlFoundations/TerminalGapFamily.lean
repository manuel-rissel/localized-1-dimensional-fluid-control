module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.TerminalSmoothing
public import ControlFoundations.ForcedPulse
public import ControlFoundations.ForcedFlowPhysical

/-!
# A rapid motion followed by a free interval

We choose the end of the pulse interval before choosing its length.
For the ideal compact family the last free interval gives a small
error in the phase norm. On that fixed interval the smoothing map
turns an incoming L² tolerance into a phase tolerance.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.TerminalSmoothing

open Set FlowAnalysis RealSmoothSobolev PhysicalPhaseSpace Registry
open ForcedEvolution ForcedReach Families
open PhysicalObservations (realization realization_realize representativeField
  toL2_representativeField)

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1400000

variable {ν T b : ℝ} {m r : ℕ} {f : ℝ → L2} {K : Type}
  [TopologicalSpace K] [CompactSpace K] {G : Fin 2 → C(Torus,Registry.Plane)}

/-- The free solution operator on any prescribed positive subinterval
is continuous from the physical energy space to the strong phase space. -/
theorem gap_endpoint (hν : 0 < ν) (hf : PrescribedForce r T f)
    {a : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) (hab : a < b) :
    ∃ S : C({x : L2 // Velocity x}, phase (max 2 r)),
      ∀ x, ∃ u, Solution ν (b-a) x.val (fun t => f (a+t)) u ∧
        realization (max 2 r) (S x).val = u (b-a) := by
  have hd := sub_pos.mpr hab
  exact continuous_endpoint hν hd
    (ForceCost.shift_prescribed hf ha hd.le (by rwa [add_sub_cancel]))

/-- Both endpoint families are continuous in the strong norm. No
additional force is applied between the two times. -/
def FreeFamily (ν : ℝ) (f : ℝ → L2) (a b : ℝ) (X Y : C(K,phase m)) : Prop :=
  ∀ p, ∃ u, Solution ν (b-a) (realization m (X p).val) (fun t => f (a+t)) u ∧
    u (b-a) = realization m (Y p).val

/-- The terminal free evolution is close to the identity uniformly
on compact families, allowing a perturbation of the initial family. -/
theorem short_gap (hν : 0 < ν) (hf : PrescribedForce r T f)
    (Z : C(K,phase (max 2 r))) (ε : ℝ) (hε : 0 < ε) :
    ∃ d > 0, ∀ b, 0 ≤ b → b < T → T-b < d →
      ∀ X, dist X Z < d → ∃ Y, FreeFamily ν f b T X Y ∧ dist Y Z < ε := by
  obtain ⟨d,hd,hclose⟩ := ForcedPulse.idle (m := max 2 r) (by omega) hν (ForceCost.approximation hf) (free_endpoint hν hf)
    (fun _ => 0) (fun _ => solenoidalFields.zero_mem) Z ε hε
  refine ⟨d,hd,?_⟩
  intro b hb hbT hlen X hX
  obtain ⟨Y,hY,herr⟩ := hclose b T hb le_rfl hbT hlen X hX
  refine ⟨Y,?_,herr⟩
  intro p
  obtain ⟨c,_,u,hu,he⟩ := hY.2 p
  have hzero : toL2 (representativeField 0) = 0 := by
    rw [toL2_representativeField,← realization_realize 0 0,map_zero,map_zero]
  have hz : totalForce (fun s => f (b+s)) (fun _ => representativeField 0) c =
      (fun s => f (b+s)) := by
    funext t
    simp only [totalForce,forcing,hzero,smul_zero,Finset.sum_const_zero,add_zero]
  rw [hz] at hu
  exact ⟨u,hu,he⟩

/-- For this fixed gap the required input accuracy is measured only
in the physical L² norm. It can depend on the gap and the family. -/
theorem fixed_gap (hν : 0 < ν) (hf : PrescribedForce r T f)
    (hb : 0 ≤ b) (hbT : b < T) {X Y : C(K,phase (max 2 r))}
    (hfree : FreeFamily ν f b T X Y) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ U : C(K,phase (max 2 r)),
      (∀ p, dist (realization (max 2 r) (U p).val) (realization (max 2 r) (X p).val) < ρ) →
      ∃ Z, FreeFamily ν f b T U Z ∧ dist Z Y < ε := by
  let m := max 2 r
  have hd := sub_pos.mpr hbT
  have hshift := ForceCost.shift_prescribed hf hb hd.le (show b+(T-b) ≤ T by rw [add_sub_cancel])
  obtain ⟨S,hS⟩ := gap_endpoint hν hf hb le_rfl hbT
  have hvel (x : phase m) : Velocity (realization m x.val) := by
    obtain ⟨F,hF⟩ := free_endpoint hν hf b T hb le_rfl hbT
    obtain ⟨u,hu,_⟩ := hF x
    exact hu.initial ▸ hu.solenoidal 0 ⟨le_rfl,hd.le⟩
  let J : C(phase m,{x : L2 // Velocity x}) :=
    ⟨fun x => ⟨realization m x.val,hvel x⟩,
      ((realization m).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hY : S.comp (J.comp X) = Y := by
    ext1 p
    apply Subtype.ext
    apply realization_injective m
    obtain ⟨u,hu,he⟩ := hS (J (X p))
    obtain ⟨v,hv,hve⟩ := hfree p
    exact he.trans ((EnergyComparison.unique hν hd hshift hu hv
      (right_mem_Icc.mpr hd.le)).trans hve)
  have hc : Continuous (fun V : C(K,{x : L2 // Velocity x}) => S.comp V) :=
    ContinuousMap.continuous_postcomp S
  obtain ⟨ρ,hρ,hclose⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (x := J.comp X)) ε hε
  refine ⟨ρ,hρ,?_⟩
  intro U hU
  refine ⟨S.comp (J.comp U),?_,?_⟩
  · intro p
    obtain ⟨u,hu,he⟩ := hS (J (U p))
    exact ⟨u,hu,he.symm⟩
  · rw [← hY]
    exact hclose ((ContinuousMap.dist_lt_iff hρ).mpr hU)

/-- The rapid-motion hypothesis, with the output error measured in L². -/
def EnergyShift (e : Evolution C(K,phase m)) (X Y : C(K,phase m)) : Prop :=
  ∀ ε > 0, ∃ d > 0, ∀ a b, 0 ≤ a → b ≤ e.terminalTime → a < b → b-a < d →
    ∀ U, dist U X < d → ∃ V, e.reaches a b U V ∧
      ∀ p, dist (realization m (V p).val) (realization m (Y p).val) < ε

theorem energyShift_of_relates {e : Evolution C(K,phase m)} {X Y : C(K,phase m)}
    (h : e.Relates X Y) : EnergyShift e X Y := by
  intro ε hε
  let J : C(phase m,L2) := ⟨fun x => realization m x.val,
    (realization m).continuous.comp continuous_subtype_val⟩
  have hc : Continuous (fun V : C(K,phase m) => J.comp V) :=
    ContinuousMap.continuous_postcomp J
  obtain ⟨ρ,hρ,hclose⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := Y)) ε hε
  obtain ⟨d,hd,hprop⟩ := h ρ hρ
  refine ⟨d,hd,?_⟩
  intro a b ha hb hab hlen U hU
  obtain ⟨V,hV,herr⟩ := hprop a b ha hb hab hlen U hU
  exact ⟨V,hV,(ContinuousMap.dist_lt_iff hε).mp (hclose herr)⟩

/-- First choose b = T - τ, then a = b - h. The first interval
realizes the shift up to a physical energy error, the second is free.
Both intervals lie in the second half of the time window. -/
theorem pulse_and_gap (hν : 0 < ν) (hT : 0 < T) (hf : PrescribedForce r T f)
    (I : ℝ → C(K,phase (max 2 r))) (hi : Continuous I)
    (W : C(K,phase (max 2 r)))
    (hrel : ∀ b, EnergyShift (evolution K G (max 2 r) ν T f (free_endpoint hν hf))
      (I b) (I b + W)) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b, 0 ≤ a ∧ a < b ∧ b < T ∧ T-a < T/2 ∧ ∃ U Z,
      (evolution K G (max 2 r) ν T f (free_endpoint hν hf)).reaches a b (I a) U ∧
      FreeFamily ν f b T U Z ∧ dist Z (I T + W) < ε := by
  obtain ⟨d,hd,hgap⟩ := short_gap hν hf (I T + W) _ (half_pos hε)
  have hi' : Continuous (fun t => I t + W) := hi.add continuous_const
  obtain ⟨s,hs,hcont⟩ := Metric.continuousAt_iff.mp (hi'.continuousAt (x := T)) d hd
  have ht : 0 < T/4 := by positivity
  obtain ⟨τ,hτ,hτ'⟩ := exists_between (lt_min ht (lt_min hd hs))
  obtain ⟨hτT,hτd,hτs⟩ : τ < T/4 ∧ τ < d ∧ τ < s := by
    simpa only [lt_min_iff] using hτ'
  let b := T - τ
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hbT : b < T := sub_lt_self T hτ
  have hX : dist (I b + W) (I T + W) < d := hcont (by
    simpa only [b,Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos hτ] using hτs)
  obtain ⟨Y,hY,herr⟩ := hgap b hb hbT (by dsimp [b]; linarith) (I b + W) hX
  obtain ⟨ρ,hρ,hsmooth⟩ := fixed_gap hν hf hb hbT hY _ (half_pos hε)
  obtain ⟨d',hd',hpulse⟩ := hrel b ρ hρ
  obtain ⟨s',hs',hcont'⟩ := Metric.continuousAt_iff.mp (hi.continuousAt (x := b)) d' hd'
  obtain ⟨h,hh,hh'⟩ := exists_between (lt_min ht (lt_min hd' hs'))
  obtain ⟨hhT,hhd,hhs⟩ : h < T/4 ∧ h < d' ∧ h < s' := by
    simpa only [lt_min_iff] using hh'
  let a := b - h
  have ha : 0 ≤ a := by dsimp [a,b]; linarith
  have hab : a < b := sub_lt_self b hh
  have hI : dist (I a) (I b) < d' := hcont' (by
    simpa only [a,Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos hh] using hhs)
  obtain ⟨U,hU,hclose⟩ := hpulse a b ha hbT.le hab (by dsimp [a]; linarith) (I a) hI
  obtain ⟨Z,hZ,hfinal⟩ := hsmooth U hclose
  refine ⟨a,b,ha,hab,hbT,by dsimp [a,b]; linarith,U,Z,hU,hZ,?_⟩
  exact (dist_triangle Z Y _).trans_lt ((add_lt_add hfinal herr).trans_eq (add_halves ε))

end ControlFoundations.TerminalSmoothing
