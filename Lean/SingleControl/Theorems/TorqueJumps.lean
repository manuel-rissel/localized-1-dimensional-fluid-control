module
public import SingleControl.Theorems.TorqueTrack

/-! # One duration bound for every initial and final moment -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Torque
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage Shifts WallEvolution AngularExample DiskControl
open SingleControl.Energy
open SingleControl.UniformReturn SingleControl.UniformReturn.Bounded
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {o : Plane} {R : ℝ}
variable {U V : Data Ω} {K l L T ν a b h m d M : ℝ}

variable {ε : ℝ}

/-- The scalar parameters m and n are the incoming and target moments. -/
def start (dom : Domain Ω Γ) (U V : Data Ω) (ν h m n : ℝ) :=
  view dom (ramp U V ν h (n-m) m)

def finish (dom : Domain Ω Γ) (U V : Data Ω) (ν h m n : ℝ) :=
  view dom (ramp U V ν h (n-m) n)

theorem Circular.uniform (p : Circular dom o U V)
    (hl : 0 < l) (L R M : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T a b, Window T a b → b-a < δ →
      ∀ q : Parameters Ω l L R T, ∀ m n : ℝ, |m| ≤ M → |n| ≤ M →
      dist (idle dom hl a b q (start dom U V q.ν (b-a) m n))
        (finish dom U V q.ν (b-a) m n) < ε := by
  obtain ⟨K,⟨k⟩⟩ := dom.velocity_interpolation
  obtain ⟨A,hA,hu⟩ := gradient_estimate k p.first.1
  obtain ⟨B,hB,hv⟩ := gradient_estimate k p.second.1
  let e := fun h : ℝ =>
    Real.exp (1+2*cost l M A B) * (h*(2*(R^2+h*loadSize dom V L M ^ 2)))
  have hc : Continuous e := by unfold e; fun_prop
  have h₀ : e 0 < ε^2 := by simpa [e] using sq_pos_of_pos he
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    (hc.continuousAt.eventually (gt_mem_nhds h₀))
  refine ⟨min 1 δ,lt_min zero_lt_one hδ,fun T a b hab hs q m n hm hn => ?_⟩
  obtain ⟨hh,hs⟩ := lt_min_iff.mp hs
  have hd := (abs_sub n m).trans ((add_le_add hn hm).trans_eq (two_mul M).symm)
  have hb : dist (b-a) 0 < δ := by rw [Real.dist_eq,sub_zero,abs_of_pos (sub_pos.mpr hab.2.1)]; exact hs
  have ht := p.track hu hv hA hB hl hab hh.le q hm hd
  rw [add_sub_cancel] at ht
  exact lt_of_pow_lt_pow_left₀ 2 he.le (ht.trans_lt (h hb))

def firstJump (dom : Domain Ω Γ) (U V : Data Ω) (ν h : ℝ) (x y : Solenoidal Ω) :=
  start dom U V ν h (angular dom x) (angular dom y) - x

def lastJump (dom : Domain Ω Γ) (U V : Data Ω) (ν h : ℝ) (x y : Solenoidal Ω) :=
  y - finish dom U V ν h (angular dom x) (angular dom y)

theorem Circular.kernel (p : Circular dom o U V) (ν h : ℝ) (x y : Solenoidal Ω) :
    firstJump dom U V ν h x y ∈ (angular dom).ker ∧
    lastJump dom U V ν h x y ∈ (angular dom).ker := by
  change angular dom (firstJump dom U V ν h x y) = 0 ∧
    angular dom (lastJump dom U V ν h x y) = 0
  rw [firstJump,lastJump,start,finish,map_sub,map_sub,p.level,p.level,sub_self,sub_self]
  exact ⟨rfl,rfl⟩

theorem jump_error (dom : Domain Ω Γ) (hl : 0 < l)
    (q : Parameters Ω l L R T) (a b : ℝ) (U V : Data Ω) (x y : Solenoidal Ω) :
    dist (idle dom hl a b q (x + firstJump dom U V q.ν (b-a) x y) +
      lastJump dom U V q.ν (b-a) x y) y =
    dist (idle dom hl a b q (start dom U V q.ν (b-a) (angular dom x) (angular dom y)))
      (finish dom U V q.ν (b-a) (angular dom x) (angular dom y)) := by
  rw [firstJump,lastJump,add_sub_cancel,dist_eq_norm,dist_eq_norm]
  congr 1
  abel

end SingleControl.Theorems.Torque
