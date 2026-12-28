module
public import SingleControl.PacketCutChain
public import SingleControl.PacketCutDetour
public import SingleControl.PacketCutSepBand
public import SingleControl.PacketCutSepProbe
import Mathlib.Tactic.Linarith

/-! # Choosing all separation data before the small spatial scale -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open Set Filter Metric
open scoped Topology ContDiff

/-- Unscaled input data. No distinctness or nonvanishing condition
on the other weights is required. -/
structure Band (J P : Type) where
  U : Set ℝ
  t₀ : ℝ
  j : J
  m : ℝ
  w : J → ℝ → ℝ
  X : J → ℝ → Pt
  V : P → J → ℝ → Pt
  op : IsOpen U
  pos : U ⊆ Ioi 0
  mem : t₀ ∈ U
  flux : 0 < m
  out : ∀ i, ∀ t ∈ U, (X i t).2 ≤ -m
  smooth : ∀ i, ContDiffOn ℝ ∞ (w i) U
  nz : ∀ t ∈ U, w j t ≠ 0
  conX : ∀ i, ContinuousOn (X i) U
  conV : ∀ p i, ContinuousOn (V p i) U
  weights : ∀ i k, EqOn (w i) (w k) U ∨ ∀ t ∈ U, w i t ≠ w k t
  tuples : ∀ i k, (∀ t ∈ U, Tied w X V i k t) ∨ ∀ t ∈ U, ¬ Tied w X V i k t

namespace Band
variable {J P : Type} (B : Band J P)

def W (i : J) : Prop := B.w i B.t₀ = B.w B.j B.t₀
def C (i : J) : Prop := Tied B.w B.X B.V i B.j B.t₀

theorem eqW (i : J) {t : ℝ} (ht : t ∈ B.U) : B.w i t = B.w B.j t ↔ B.W i :=
  persistent_at (Q := fun u => B.w i u = B.w B.j u) B.mem
    ((B.weights i B.j).imp_left fun h _ hu => h hu) ht

theorem eqC (i : J) {t : ℝ} (ht : t ∈ B.U) : Tied B.w B.X B.V i B.j t ↔ B.C i :=
  persistent_at B.mem (B.tuples i B.j) ht

theorem levels {K : Set ℝ} (hk : IsCompact K) (hs : K ⊆ B.U) :
    Levels B.U K B.w B.j := by
  refine ⟨B.op,hk,hs,B.smooth,fun _ ht => B.nz _ (hs ht),fun i => ?_⟩
  exact (B.weights i B.j).imp (fun h => h.mono hs) (fun h _ ht => h _ (hs ht))

variable [Fintype P]

def centre (d a : ℝ) (b : P → ℝ) (i : J) : Pt :=
  (0,d) + drift B.X B.V a b i B.t₀

/-- Quantities fixed before θ. -/
structure Ready (K : Set ℝ) (a : ℝ) (b : P → ℝ) (d r M α : ℝ) : Prop where
  lev : Levels B.U K B.w B.j
  ap : 0 < a
  bp : ∀ p, 0 < b p
  dp : 0 < d
  dm : 10*d < B.m
  rp : r ∈ Ioo (0:ℝ) (d/16)
  mp : 0 < M
  slope : α ∈ Ioo (0:ℝ) d
  totalX : a*M < d/8
  totalV : (∑ p, b p*M) < d/128
  bound : ∀ i, ∀ t ∈ K, ‖B.X i t‖ < M ∧ ∀ p, ‖B.V p i t‖ < M
  disc : ∀ i, ∀ t ∈ K, dist (drift B.X B.V a b i t) (drift B.X B.V a b i B.t₀) < r/8
  core : ∀ i, Core d (B.centre d a b i)
  exactClass : ∀ i k, B.w i B.t₀ = B.w k B.t₀ →
    (B.centre d a b i = B.centre d a b k ↔ Tied B.w B.X B.V i k B.t₀)
  gap : ∀ i k, B.centre d a b i ≠ B.centre d a b k →
    4*r < dist (B.centre d a b i) (B.centre d a b k)
  free : ∀ i, B.centre d a b i ≠ B.centre d a b B.j → ∀ s ∈ Icc (0:ℝ) 1,
    4*r < dist (B.centre d a b B.j + s • (α,d)) (B.centre d a b i)

variable {B} {K : Set ℝ} {a d r M α : ℝ} {b : P → ℝ}

theorem Ready.small (h : B.Ready K a b d r M α) (i : J) {t : ℝ} (ht : t ∈ K) :
    ‖a • B.X i t‖ ≤ d/8 ∧
    ∀ v, Partial (Probe B.V b i t) v ∨ Partial (undo (Probe B.V b i t)) v →
      ‖v‖ < d/128 := by
  obtain ⟨hx,hv⟩ := h.bound i t ht
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.ap]
    exact ((mul_lt_mul_of_pos_left hx h.ap).trans h.totalX).le
  · have hl := (Finset.sum_le_sum (s := Finset.univ) fun p _ =>
      mul_le_mul_of_nonneg_left (hv p).le (h.bp p).le).trans_lt h.totalV
    exact fun _ => probe_bound (fun p => (h.bp p).le) hl

variable (B) [Fintype J]

theorem prepare (hd : 0 < d) (hm : 10*d < B.m) {A : ℝ} (ha : 0 < A)
    (D : ℝ → P → ℝ) (hb : ∀ u, 0 < u → u < A → ∀ p, 0 < D u p) :
    ∃ (a : ℝ) (b : P → ℝ) (r M α l u : ℝ), a < A ∧ (∀ p, b p < D a p) ∧
      l < B.t₀ ∧ B.t₀ < u ∧ B.Ready (Icc l u) a b d r M α := by
  have h₀ := B.op.mem_nhds B.mem
  have hx := fun i => (B.conX i).continuousAt h₀
  have hv := fun p i => (B.conV p i).continuousAt h₀
  obtain ⟨M,hM,hb',a,b,hap,ha',hbp,hX,hV,he⟩ := uniform_separation B.w hx hv hd ha D hb
  let Z := B.centre d a b
  have hz : ∀ i, Core d (Z i) := by
    intro i
    obtain ⟨hi,hv'⟩ := hb'.self_of_nhds i
    have hd' := drift_lt hap.le (fun p => (hbp p).1.le) hd
      ((mul_lt_mul_of_pos_left hi hap).trans hX)
      ((Finset.sum_le_sum (s := Finset.univ) fun p _ =>
        mul_le_mul_of_nonneg_left (hv' p).le (hbp p).1.le).trans_lt hV)
    rw [Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hd'
    simp only [Core,Z,centre,Prod.fst_add,Prod.snd_add,zero_add]
    exact ⟨hd'.1.le,by linarith [(abs_lt.mp hd'.2).1],by linarith [(abs_lt.mp hd'.2).2]⟩
  obtain ⟨α,hα,r,hr,hf,hg⟩ := corridor hd (Z B.j) Z
  obtain ⟨l,u,hl,hu,h⟩ := closed_subband ((eventually_mem_set.mpr h₀).and
    (hb'.and (drift_variation a b hx hv (div_pos hr.1 (by norm_num : (0:ℝ) < 8)))))
  refine ⟨a,b,r,M,α,l,u,ha',fun p => (hbp p).2,hl,hu,
    B.levels isCompact_Icc (fun _ ht => (h _ ht).1),hap,fun p => (hbp p).1,hd,hm,
    hr,hM,hα,hX,hV,fun i t ht => (h t ht).2.1 i,fun i t ht => (h t ht).2.2 i,hz,?_,hg,hf⟩
  intro i k hW
  rw [centre,centre,add_right_inj]
  exact he i k hW

end Band
end SingleControl.PacketCut
