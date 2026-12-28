module
public import SingleControl.PacketCutSlope
public import SingleControl.WavePacketCalculus
import Mathlib.Tactic.Linarith

/-! # Two straight sweeps with closed obstacle discs -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open Set Metric Filter Real
open scoped Topology
variable {J : Type} [Finite J] {d θ r A a : ℝ} {x : Pt} {Z : J → Pt}

def obstacles (Z : J → Pt) (x : Pt) (θ r : ℝ) : Set Pt :=
  ⋃ j ∈ {j | Z j ≠ x}, closedBall (θ • Z j) (θ*r)

theorem closed_obstacles (Z : J → Pt) (x : Pt) (θ r : ℝ) :
    IsClosed (obstacles Z x θ r) :=
  (toFinite _).isClosed_biUnion fun _ _ => isClosed_closedBall

def Sweep (A d : ℝ) (O : Set Pt) (p v : Pt) (r : ℝ) : Prop :=
  ∀ z ∈ closedBall p r, ∀ s ∈ Icc (0:ℝ) 1,
    (|(z+s • v).1| < A ∧ d < (z+s • v).2 ∧ (z+s • v).2 < 2) ∧ z+s • v ∉ O

def Core (d : ℝ) (x : Pt) : Prop := |x.1| ≤ d/4 ∧ 3*d/4 ≤ x.2 ∧ x.2 ≤ 5*d/4

theorem disc_box (ht : 0 < θ) (hr : r < d/16) (hx : Core d x)
    {z : Pt} (hz : z ∈ closedBall (θ • x) (θ*r)) :
    |z.1| < θ*d/2 ∧ θ*d/2 < z.2 ∧ z.2 < 3*(θ*d)/2 := by
  have h := coords (mem_closedBall.mp hz)
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_le] at h
  obtain ⟨ha,hb,hc⟩ := hx
  rw [abs_le] at ha
  have h₀ := mul_lt_mul_of_pos_left hr ht
  have h₁ := mul_le_mul_of_nonneg_left ha.1 ht.le
  have h₂ := mul_le_mul_of_nonneg_left ha.2 ht.le
  have h₃ := mul_le_mul_of_nonneg_left hb ht.le
  have h₄ := mul_le_mul_of_nonneg_left hc ht.le
  have hpos : 0 ≤ θ*d := mul_nonneg ht.le (by linarith)
  obtain ⟨⟨_,_⟩,_,_⟩ := h
  rw [abs_lt]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

omit [Finite J] in
theorem detour (hd : 0 < d) (ha : a ∈ Ioo (0:ℝ) d)
    (hr : r ∈ Ioo (0:ℝ) (d/16)) (hx : Core d x) (hz : ∀ j, Core d (Z j))
    (hf : ∀ j, Z j ≠ x → ∀ s ∈ Icc (0:ℝ) 1, 4*r < dist (x+s • (a,d)) (Z j))
    (ht : 0 < θ) (hsmall : θ*d < 1/4) (hA : 2*(θ*d) < A) (hπ : A < π) :
    (∀ z ∈ obstacles Z x θ r, |z.1| < π) ∧
    ∃ v u : Pt,
      Sweep A (θ*d/4) (obstacles Z x θ r) (θ • x) v (θ*r) ∧
      Sweep A (θ*d/4) (obstacles Z x θ r) (θ • x+v) u (θ*r) ∧
      dist (θ • x + v + u) (0,1) ≤ 2*(θ*d) ∧ (θ • x + v + u).2 = 1 := by
  let v : Pt := θ • (a,d)
  let p := θ • x + v
  let u : Pt := (0,1-p.2)
  have hp : 0 < θ*d := mul_pos ht hd
  have obs : ∀ z ∈ obstacles Z x θ r, |z.1| < π ∧ z.2 < 3*(θ*d)/2 := by
    intro z hz'
    obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp hz'
    obtain ⟨hb,_,hc⟩ := disc_box ht hr.2 (hz j) hj
    exact ⟨by linarith,hc⟩
  have moved : ∀ z ∈ closedBall p (θ*r), |z.1| < 2*(θ*d) ∧
      3*(θ*d)/2 < z.2 ∧ z.2 < 1 := by
    intro z h
    have hh : z - v ∈ closedBall (θ • x) (θ*r) := by
      rw [mem_closedBall,← dist_add_right _ _ v,sub_add_cancel]
      exact mem_closedBall.mp h
    obtain ⟨hb,hc,he⟩ := disc_box ht hr.2 hx hh
    simp only [v,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_lt] at hb hc he
    have h₁ := mul_lt_mul_of_pos_left ha.2 ht
    have h₂ := mul_pos ht ha.1
    rw [abs_lt]
    exact ⟨⟨by linarith [hb.1],by linarith [hb.2]⟩,by linarith,by linarith⟩
  obtain ⟨hp₁,_,hp₂⟩ := moved p (mem_closedBall_self (mul_pos ht hr.1).le)
  refine ⟨fun z h => (obs z h).1,v,u,?_,?_,?_,?_⟩
  · intro z h s hs
    constructor
    · obtain ⟨hb,hc,he⟩ := disc_box ht hr.2 hx h
      have h₁ := mul_lt_mul_of_pos_left ha.2 ht
      have h₂ := mul_pos ht ha.1
      have h₃ := mul_le_of_le_one_left h₂.le hs.2
      have h₄ := mul_nonneg hs.1 h₂.le
      have h₅ := mul_le_of_le_one_left hp.le hs.2
      have h₆ := mul_nonneg hs.1 hp.le
      simp only [v,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_lt]
      exact ⟨⟨by linarith [(abs_lt.mp hb).1],by linarith [(abs_lt.mp hb).2]⟩,
        by linarith,by linarith⟩
    intro hbad
    obtain ⟨j,hj,hb⟩ := mem_iUnion₂.mp hbad
    have hm := (dist_triangle (θ • (x+s • (a,d))) (z+s • v) (θ • Z j)).trans
      (add_le_add (le_refl _) (mem_closedBall.mp hb))
    rw [scale_dist ht,smul_add,smul_comm θ s,dist_add_right,dist_comm (θ • x)] at hm
    have hh := mul_lt_mul_of_pos_left (hf j hj s hs) ht
    have hh' := mem_closedBall.mp h
    linarith [mul_pos ht hr.1]
  · intro z h s hs
    obtain ⟨hb,hc,he⟩ := moved z h
    have hl := mul_nonneg hs.1 (sub_nonneg.mpr hp₂.le)
    have hu := mul_le_of_le_one_left (sub_nonneg.mpr hp₂.le) hs.2
    have hu' : p.2 > 0 := by
      linarith [(moved p (mem_closedBall_self (mul_pos ht hr.1).le)).2.1]
    have hD : 3*(θ*d)/2 < (z + s • u).2 := by
      simp only [u,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
      linarith
    refine ⟨⟨by simpa [u] using hb.trans hA,by linarith,?_⟩,fun h' =>
      (obs _ h').2.not_ge hD.le⟩
    simp only [u,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    linarith
  · change dist (p+u) _ ≤ _
    simp only [Prod.dist_eq,Real.dist_eq,u,Prod.fst_add,Prod.snd_add,add_zero,sub_zero,
      add_sub_cancel,sub_self,abs_zero,max_le_iff]
    exact ⟨hp₁.le,by positivity⟩
  · change (p+u).2 = _
    simp [u]

end SingleControl.PacketCut
