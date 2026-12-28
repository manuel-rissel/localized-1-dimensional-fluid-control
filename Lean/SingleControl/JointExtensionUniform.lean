module
public import SingleControl.JointExtensionPrograms

/-! # Uniform simultaneous approximation on independent compact families -/

@[expose] public noncomputable section
namespace SingleControl.Reflection.Joint
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Reset
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ : ℝ → ℝ}
    {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
    {T a b η ε : ℝ} {A : L → ℝ → ℝ} {I J : Set ℝ} {G : C(L,Signals c T)}
    {n : ℕ} {S : Finset (Fin n)} {P : Fin n → BoundaryData c} {D : Fin n → L → ℝ → ℝ}
    {w : BoundaryData c}

open SingleControl.Pulse.Cartesian SingleControl.Calibration
variable {M : ℝ}

variable {s : ℝ} {W : Fin n → ℕ → ℝ → ℝ} {C : ℝ}

variable (r : ∀ m, Program dom Y φ w P S T s M A D W m)
  {X : C(K,Solenoidal Ω)} {f : C(K,Drive Ω T)} {Z : C(K × L,Scalar Ω)}
  {Z' : ℕ → C(K × L,Scalar Ω)}


theorem moving_limit (hY : ProfileLift p Y) (hs : s ∈ Ioo 0 T)
    (hM : 0 ≤ M) (hA : Cone.Background T T I A) (hD : ∀ j, Cone.Background T T I (D j))
    (hi : I ⊆ Ioo 0 s) (hB : ∀ y t, ‖A y t‖ ≤ M) (hW : ∀ j, Weight T C (W j))
    (hg : ListSignal w A S P D G)
    (hZ : ∀ k y, Reads dom Y (X k) (f k) (A y) (G y) (Z (k,y)))
    (hZ' : ∀ m k y, Reads dom Y (X k) (f k) ((r m).B y) ((r m).H y) (Z' m (k,y)))
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    {u : ℕ → K × L} {v : K × L}
    (hx : Tendsto (fun m => X (u m).1) atTop (𝓝 (X v.1)))
    (hf : Tendsto (fun m => f (u m).1) atTop (𝓝 (f v.1)))
    (hu : TendstoUniformlyOn (fun j => A (u j).2) (A v.2) atTop (Icc 0 T))
    (hd : ∀ i, TendstoUniformlyOn (fun m => D i (u m).2) (D i v.2) atTop (Icc 0 T)) :
    Tendsto (fun m => Z' (σ m) (u m)) atTop (𝓝 (Z v)) := by
  let y := fun m => (u m).2
  obtain ⟨a',a,ha,ha',he⟩ := amplitudes r (y' := y) hσ hA hu
  obtain ⟨R,hR⟩ := bound_load r hf y σ
  have hL := hg.loadLimit dom (G' := fun m => (r (σ m)).H)
    (y' := y) (y := v.2) hA hD
    (fun m => (r (σ m)).signal) (fun m => (r (σ m)).bg)
    (fun m => (r (σ m)).timed) hf
    (fun _ ht => primitive_limit ha ha' he ht)
    (fun i _ ht => (hW i).primitive (fun m => ((hD i).valid (y m)).smooth.continuous)
      ((hD i).valid v.2).smooth.continuous (hd i) hσ ht)
  exact read_limit hY hs.1 hs.2 hx hf ha ha' (hA.valid v.2).smooth.continuous
    (fun m => ((r (σ m)).bg.valid (y m)).smooth.continuous) he hM
    (fun t _ => hB _ t) (fun m t _ => (r (σ m)).size _ t) hR hL (hZ v.1 v.2)
    (fun m => hZ' (σ m) (u m).1 (u m).2) (hg.idle hA hD hs.1.le hi v.2)
    (fun m => (r (σ m)).signal.idle (r (σ m)).bg (r (σ m)).timed hs.1.le (r (σ m)).inner (y m))

theorem uniform [CompactSpace K] [CompactSpace L] (hY : ProfileLift p Y)
    (hs : s ∈ Ioo 0 T) (hM : 0 ≤ M)
    (hA : Cone.Background T T I A) (hD : ∀ j, Cone.Background T T I (D j))
    (hi : I ⊆ Ioo 0 s) (hB : ∀ y t, ‖A y t‖ ≤ M) (hW : ∀ j, Weight T C (W j))
    (hg : ListSignal w A S P D G)
    (hZ : ∀ k y, Reads dom Y (X k) (f k) (A y) (G y) (Z (k,y)))
    (hZ' : ∀ m k y, Reads dom Y (X k) (f k) ((r m).B y) ((r m).H y) (Z' m (k,y))) :
    Follows (fun m => Z' m) Z := by
  have hx : Continuous (fun x : K × L => X x.1) := X.continuous.comp continuous_fst
  have hf : Continuous (fun x : K × L => f x.1) := f.continuous.comp continuous_fst
  have h := ((Tracks.image hx).and (Tracks.image hf)).and
    (((tracks_controls (K := K) hA 0 T).and (tracks_many (K := K) hD)).and
      (Tracks.image Z.continuous))
  apply following h
  intro σ hσ u v hu
  exact ⟨moving_limit r hY hs hM hA hD hi hB hW hg hZ hZ' hσ hu.1.1 hu.1.2
    hu.2.1.1 hu.2.1.2,hu.2.2⟩

include r in
theorem realize [CompactSpace K] [T2Space K] [CompactSpace L] (hY : ProfileLift p Y)
    (hs : s ∈ Ioo 0 T) (hM : 0 ≤ M)
    (hA : Cone.Background T T I A) (hD : ∀ j, Cone.Background T T I (D j))
    (hi : I ⊆ Ioo 0 s) (hB : ∀ y t, ‖A y t‖ ≤ M) (hW : ∀ j, Weight T C (W j))
    (hg : ListSignal w A S P D G) (hη : 0 < η) (hε : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) :
    ∃ B, Realizes dom Y φ X F A G B η ε := by
  have ht := hs.1.trans hs.2
  obtain ⟨Z,hZ⟩ := hg.response dom hY ht hA hD X F
  choose V hV using fun m => (r m).signal.response dom hY ht (r m).bg (r m).timed X F
  have hu := uniform r hY hs hM hA hD hi hB hW hg hZ (Z' := V) hV
  obtain ⟨m,hm,hm'⟩ := ((hu.uniform (half_pos hε)).and
    (scale_limit.eventually (gt_mem_nhds (half_pos hη)))).exists
  obtain ⟨B,hB',he,hp,h⟩ := (r m).sim.full hY ht (r m).bg (half_pos hη) (half_pos hε) X F
  refine ⟨B,hB',fun y => (he y).trans ((r m).total y),?_,?_⟩
  · intro y t
    exact (abs_sub_le _ (Pulse.primitive ((r m).B y) t) _).trans_lt
      ((add_lt_add (hp y t) (((r m).near y t).trans hm')).trans_eq (add_halves _))
  intro k y g h' z q hz hq
  rw [hq.unique (hZ k y) hY (hA.valid y).smooth.continuous ht.le]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add (h k y g h' z _ hz (hV m k y)) (hm (k,y))).trans_eq (add_halves _))


end SingleControl.Reflection.Joint
