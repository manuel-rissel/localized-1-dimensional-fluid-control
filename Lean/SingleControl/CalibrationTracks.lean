module
public import SingleControl.CalibrationFamily
public import SingleControl.PulseTracks
public import SingleControl.ConeHeatRestrict
public import SingleControl.MeshTarget
public import SingleControl.JointWallAvailable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Sequential tests on compact parameter spaces -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.JointWall SingleControl.Cone.Rough SingleControl.Mesh Planar.ArcControl
open scoped InnerProductSpace
set_option maxHeartbeats 1100000

variable {Ω Γ : Set Plane} {T η ε : ℝ} {c : Arcs Ω Γ} {dom : Domain Ω Γ}
  {Y : H Ω} {φ ψ : ℝ → ℝ} {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {X : C(K,Solenoidal Ω)} {f : C(K,Reset.Drive Ω T)}
  {A : L → ℝ → ℝ} {G : C(L,Signals c T)}

variable {D : L → ℝ → ℝ} {I J : Set ℝ} {a b s : ℝ}
  {Z : C(K × L,Scalar Ω)}

open SingleControl.Pulse.Cartesian (Tracks)

theorem tracks_uniform (ha : Cone.Background T T I A) (a b : ℝ) :
    Tracks (fun (u : ℕ → L) (v : L) => TendstoUniformlyOn (fun n => A (u n)) (A v) atTop (Icc a b)) := by
  let g (s : L) : C(Icc a b,ℝ) :=
    ⟨fun t => A s t,(joint ha).comp (continuous_const.prodMk continuous_subtype_val)⟩
  have hc : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _
    ((joint ha).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  apply (Tracks.image hc).mono
  intro u v h
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn
  intro t hmem
  rw [dist_comm]
  exact (ContinuousMap.dist_apply_le_dist (f := g (u n)) (g := g v) ⟨t,hmem⟩).trans_lt hn

theorem tracks_controls (ha : Cone.Background T T I A) (a b : ℝ) :
    Tracks (fun (u : ℕ → K × L) v =>
      TendstoUniformlyOn (fun n => A (u n).2) (A v.2) atTop (Icc a b)) := by
  obtain ⟨S,t,m,f,hf,h⟩ := tracks_uniform ha a b
  exact ⟨S,t,m,f ∘ Prod.snd,hf.comp continuous_snd,fun u v ht => h (Prod.snd ∘ u) v.2 ht⟩

structure Along (X : C(K,Solenoidal Ω)) (f : C(K,Reset.Drive Ω T))
    (A D : L → ℝ → ℝ) (G : C(L,Signals c T)) (Z : C(K × L,Scalar Ω))
    (a b : ℝ) (u : ℕ → K × L) (v : K × L) : Prop where
  start : Tendsto (fun n => (X (u n).1).val) atTop (𝓝 (X v.1).val)
  drive : Tendsto (fun n => f (u n).1) atTop (𝓝 (f v.1))
  drift : TendstoUniformlyOn (fun n => A (u n).2) (A v.2) atTop (Icc 0 T)
  scalar : TendstoUniformlyOn (fun n => D (u n).2) (D v.2) atTop (Icc a b)
  trace : Tendsto (fun n => G (u n).2) atTop (𝓝 (G v.2))
  value : Tendsto (fun n => Z (u n)) atTop (𝓝 (Z v))

theorem along_tracks (ha : Cone.Background T T I A) (hd : Cone.Background T T J D)
    (X : C(K,Solenoidal Ω)) (f : C(K,Reset.Drive Ω T))
    (G : C(L,Signals c T)) (Z : C(K × L,Scalar Ω)) (a b : ℝ) :
    Tracks (Along X f A D G Z a b) := by
  have hx : Continuous (fun i : K × L => (X i.1).val) :=
    continuous_subtype_val.comp (X.continuous.comp continuous_fst)
  have hf : Continuous (fun i : K × L => f i.1) := f.continuous.comp continuous_fst
  have hg : Continuous (fun i : K × L => G i.2) := G.continuous.comp continuous_snd
  have ht := ((Tracks.image hx).and (Tracks.image hf)).and
    (((tracks_controls (K := K) ha 0 T).and (tracks_controls (K := K) hd a b)).and
      ((Tracks.image hg).and (Tracks.image Z.continuous)))
  exact ht.mono (fun _ _ h => ⟨h.1.1,h.1.2,h.2.1.1,h.2.1.2,h.2.2.1,h.2.2.2⟩)

theorem following {U : Type} [TopologicalSpace U] [CompactSpace U]
    {P : (ℕ → U) → U → Prop} (ht : Tracks P)
    {W : ℕ → U → Scalar Ω} {Z : U → Scalar Ω}
    (h : ∀ (p : ℕ → ℕ), Tendsto p atTop atTop →
      ∀ u v, P u v → Tendsto (fun n => W (p n) (u n)) atTop (𝓝 (Z v)) ∧
        Tendsto (fun n => Z (u n)) atTop (𝓝 (Z v))) :
    Follows W Z := by
  intro p hp k
  obtain ⟨v,σ,hσ,hh⟩ := ht.subseq k
  exact ⟨σ,hσ,Z v,h (p ∘ σ) (hp.comp hσ.tendsto_atTop) _ v hh⟩

end SingleControl.Calibration
