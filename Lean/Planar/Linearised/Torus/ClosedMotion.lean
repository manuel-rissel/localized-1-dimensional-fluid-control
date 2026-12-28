module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.Euler

/-! # One-sided endpoint derivatives in the Euler return rule

Reflect a path about each endpoint in both time and the space of smooth
fields. The two sign changes preserve the derivative at the joining time.
The same extension works in all orders, and the closed graph defining
propagation sees only values on the given interval.
-/

@[expose] public noncomputable section
namespace Planar.FourierControl
open Set Filter FlowAnalysis ControlFoundations
open RealSmoothSobolev (SmoothField realize)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open PhysicalControlReachability (rhs)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

variable {S s t ν : ℝ} {Y Z W F : ℝ → SmoothField}

/-- The velocity equation on a closed interval, with derivatives taken
only along that interval, including at both endpoints. -/
structure ClosedMotion (ν S : ℝ) (Y F : ℝ → SmoothField) : Prop where
  sol : ∀ t ∈ Icc (0:ℝ) S, Y t ∈ solenoidalFields
  deriv : ∀ m t, t ∈ Icc (0:ℝ) S →
    HasDerivWithinAt (fun r => realize m (Y r)) (rhs m ν (Y t) (F t)) (Icc 0 S) t

theorem Motion.closed (h : Motion ν S Y F) : ClosedMotion ν S Y F :=
  ⟨h.sol,fun m t ht => (h.deriv m t ht).hasDerivWithinAt⟩

private def reflectPath (S : ℝ) (Y : ℝ → SmoothField) (r : ℝ) : SmoothField :=
  if r < 0 then Y 0 + Y 0 - Y (0+0-r)
  else if S < r then Y S + Y S - Y (S+S-r)
  else Y r

private theorem reflect_eq : EqOn (reflectPath S Y) Y (Icc 0 S) := by
  intro r hr
  simp only [reflectPath,ite_eq_right (not_lt.mpr hr.1),ite_eq_right (not_lt.mpr hr.2)]

private theorem mirror_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} {a b : Set ℝ} (h : HasDerivWithinAt f v a t)
    (hb : MapsTo (fun r => t+t-r) b a) :
    HasDerivWithinAt (fun r => f t + f t - f (t+t-r)) v b t := by
  have hd : HasDerivWithinAt (fun r => t+t-r) (-1) b t :=
    ((hasDerivAt_id' t).const_sub (t+t)).hasDerivWithinAt
  have hc := h.scomp_of_eq t hd hb (add_sub_cancel_right t t).symm
  simpa only [Function.comp_apply,neg_one_smul,neg_neg] using (hc.const_sub (f t + f t))

private theorem reflect_deriv (hS : 0 < S) (ht : t ∈ Icc 0 S) (m : ℕ)
    {v : TorusSobolev.Sobolev (m : ℝ)}
    (h : HasDerivWithinAt (fun r => realize m (Y r)) v (Icc 0 S) t) :
    HasDerivAt (fun r => realize m (reflectPath S Y r)) v t := by
  have h₀ : HasDerivWithinAt (fun r => realize m (reflectPath S Y r)) v (Icc 0 S) t :=
    h.congr_of_mem (fun r hr => congrArg (realize m) (reflect_eq hr)) ht
  rcases ht.1.eq_or_lt with e|h₁
  · subst t
    have hL : MapsTo (fun r : ℝ => 0+0-r) (Icc (-S) 0) (Icc 0 S) := by
      intro r hr
      constructor <;> linarith [hr.1,hr.2]
    have hd : HasDerivWithinAt (fun r => realize m (reflectPath S Y r)) v (Icc (-S) 0) 0 := by
      refine (mirror_deriv h hL).congr_of_mem ?_ (right_mem_Icc.mpr (by linarith))
      intro r hr
      rcases hr.2.eq_or_lt with e|hneg
      · subst r
        rw [reflect_eq (left_mem_Icc.mpr hS.le),add_sub_cancel_right,add_sub_cancel_right]
      · simp only [reflectPath,ite_eq_left hneg,map_sub,map_add]
    apply (hd.union h₀).hasDerivAt
    filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hS) hS] with r hr
    exact (le_total r 0).imp (fun h => ⟨hr.1,h⟩) (fun h => ⟨h,hr.2⟩)
  rcases ht.2.eq_or_lt with e|h₂
  · subst t
    have hR : MapsTo (fun r => S+S-r) (Icc S (S+S)) (Icc 0 S) := by
      intro r hr
      constructor <;> linarith [hr.1,hr.2]
    have hd : HasDerivWithinAt (fun r => realize m (reflectPath S Y r)) v (Icc S (S+S)) S := by
      refine (mirror_deriv h hR).congr_of_mem ?_ (left_mem_Icc.mpr (by linarith))
      intro r hr
      rcases hr.1.eq_or_lt with e|hpos
      · subst r
        rw [reflect_eq (right_mem_Icc.mpr hS.le),add_sub_cancel_right,add_sub_cancel_right]
      · simp only [reflectPath,ite_eq_right (not_lt.mpr (hS.trans hpos).le),ite_eq_left hpos,map_sub,map_add]
    apply (h₀.union hd).hasDerivAt
    filter_upwards [Icc_mem_nhds hS (lt_add_of_pos_right S hS)] with r hr
    exact (le_total r S).imp (fun h => ⟨hr.1,h⟩) (fun h => ⟨h,hr.2⟩)
  exact h₀.hasDerivAt (Icc_mem_nhds h₁ h₂)

/-- One extension of the whole trajectory works simultaneously at
every Sobolev order. No equation outside the interval is asserted. -/
theorem ClosedMotion.extend (h : ClosedMotion ν S Y F) (hS : 0 < S) :
    ∃ Z, Motion ν S Z F ∧ EqOn Z Y (Icc 0 S) := by
  refine ⟨reflectPath S Y,⟨?_,?_⟩,reflect_eq⟩
  · intro t ht
    rw [reflect_eq ht]
    exact h.sol t ht
  · intro m t ht
    rw [reflect_eq ht]
    exact reflect_deriv hS ht m (h.deriv m t ht)

theorem Linearized.congr_path (h : Linearized Y s S W) (he : EqOn Z Y (Icc s S)) :
    Linearized Z s S W := by
  refine ⟨h.sol,?_⟩
  intro m t ht
  rw [he ht]
  exact h.deriv m t ht

theorem propagates_congr (he : EqOn Z Y (Icc 0 S)) (hs : s ∈ Icc 0 S) (x y : H1) :
    propagates Z s S x y ↔ propagates Y s S x y := by
  have hz := he.mono (Icc_subset_Icc_left hs.1)
  have hp : smoothPairs Z s S = smoothPairs Y s S := by
    ext p
    exact ⟨fun ⟨W,hW,h⟩ => ⟨W,hW.congr_path hz.symm,h⟩,
      fun ⟨W,hW,h⟩ => ⟨W,hW.congr_path hz,h⟩⟩
  rw [propagates,propagates,hp]

/-- Definition 4.1 with one-sided derivatives at the two endpoints. -/
def ClosedReturns (A : Submodule ℝ H1) : Prop :=
  ∀ S : ℝ, 0 < S → ∀ (D : SmoothField) (Y : ℝ → SmoothField),
  D ∈ solenoidalFields → physicalMean D = 0 →
  ClosedMotion 0 S Y (fun _ => D) → (∀ t ∈ Icc (0:ℝ) S, physicalMean (Y t) = 0) →
  realize 1 (Y 0) ∈ A → realize 1 (Y S) ∈ A → realize 1 D ∈ A →
  ∀ s ∈ Icc (0:ℝ) S, ∀ x y, propagates Y s S x y → x ∈ A → y ∈ A

theorem returns_iff_closed (A : Submodule ℝ H1) : Returns A ↔ ClosedReturns A := by
  constructor
  · intro h S hS D Y hd hm hy hμ h₀ h₁ hf s hs x y hp hx
    obtain ⟨Z,hz,he⟩ := hy.extend hS
    refine h S hS D Z hd hm hz ?_ ?_ ?_ hf s hs x y
      ((propagates_congr he hs x y).mpr hp) hx
    · intro t ht
      rw [he ht]
      exact hμ t ht
    · rwa [he (left_mem_Icc.mpr hS.le)]
    · rwa [he (right_mem_Icc.mpr hS.le)]
  · intro h S hS D Y hd hm hy
    exact h S hS D Y hd hm hy.closed

end Planar.FourierControl
