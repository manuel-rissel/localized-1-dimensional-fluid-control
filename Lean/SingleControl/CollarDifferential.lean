module

public import SingleControl.CollarSurvivors
public import SingleControl.SignedCollarKick
public import SingleControl.SignedNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The boundary differential of the phase and depth chart
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Set ℝ} {F : Finset (Separate.Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open scoped InnerProductSpace

theorem frame_components (f : Frame L) (s : ℝ) (v : Plane) :
    v = ⟪vector v, turn (vector (f.n s))⟫_ℝ • f.T s +
      ⟪vector v,-vector (f.n s)⟫_ℝ • (-f.n s) := by
  ext <;> simp [Frame.T,rotate,PiLp.inner_apply,Fin.sum_univ_two,vector]
  · linear_combination -v.1 * f.unit s
  · linear_combination -v.2 * f.unit s

namespace Projection
variable (P : Projection w z f R)

def push (X : Plane → Plane) (x : Plane) := fderiv ℝ P.P x (X x)

theorem push_smooth (hx : ContDiff ℝ ∞ X) : ContDiff ℝ ∞ (P.push X) :=
  (P.smP.fderiv_right (m := ∞) (by simp)).clm_apply hx

theorem push_at (hr : 0 < R) (X : Plane → Plane) (s : ℝ) :
    P.push X (f.point s) =
      (deriv w.q s * ⟪vector (X (f.point s)), turn (vector (f.n s))⟫_ℝ,
        z.ρ s * ⟪vector (X (f.point s)),-vector (f.n s)⟫_ℝ) := by
  have ht := P.tangent s 0 (by simpa using (show 0 < R / 4 by linarith))
  have hn := P.normal s 0 (by simpa using (show 0 < R / 4 by linarith))
  simp only [Frame.chart,zero_smul,sub_zero,Frame.J,mul_zero,one_smul] at ht hn
  unfold push
  conv_lhs => rw [frame_components f s (X (f.point s))]
  rw [map_add,map_smul,map_smul,ht,hn]
  ext <;> simp <;> ring

end Projection

theorem boundary_push (a : Aligned f c θ) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) (P : Projection (a.standard B ho hs) z f R)
    (hz : (a.standard B ho hs).Matches z K) (hr : 0 < R)
    (X : Plane → Plane) (i : Inlet.Fibre p t) (hu : u ∈ K) (hk : K ⊆ U) :
    P.push X (c.ξ (B.a i u)) = B.probe i (Separate.components c (fun x => vector (X x))) u := by
  have h := Ioo_subset_Icc_self (Aligned.interior B i (hs (hk hu)))
  have he := P.push_at hr X (Aligned.branch θ B i u)
  rw [hz _ ((a.speed B ho hs i (hk hu)).symm ▸ hu),
    a.derivative B ho hs i (hk hu),Aligned.branch,a.point _ h,a.normal _ h] at he
  exact he

end SingleControl.CollarWave
