module
public import SingleControl.SignedRealizationActual

/-! # Control of the surviving trajectories away from the pulse -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.CollarWave SingleControl.Pulse.Cartesian
open WavePacket WavePacket.Word
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ E N : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {m : Cut.OutwardLift p Y}
  {r t ε δ h u d θ L R T A : ℝ} {f : Frame L} {U K H₀ : Set ℝ} {I : Law p}
  {B : Inlet.Band p t} {q : Window B U u} {F : Finset (Probe I)}
  {e : Persistent dom B F U} {a : Aligned f c θ} {b : CollarWave.Band f Ω E δ R}
  {W : List (Leg q.levels)} {x y : Plane}

theorem slow_leg (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (b : CollarWave.Band f Ω E δ R) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : H₀ ⊆ q.levels) (l : Leg q.levels) (hl : tsupport l.a.toFun ⊆ interior H₀)
    (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ closure Ω, x ∉ inlet c → ¬ Incident B H₀ ρ x →
      ∀ y ∈ closure Ω, dist y x ≤ r*h → ‖(q.run e a b h l).flow.Z y‖ ≤ ε*h := by
  obtain ⟨D,hD,hd⟩ := separated_patch a b hρ (hs.trans (q.sub.trans e.inside)) l.a.compact hl
  obtain ⟨M,hM,hm⟩ := q.off_patch e a b l
  have hD' := hD.1
  filter_upwards [hm,Ioo_mem_nhdsGT (div_pos hD' hr),
    Ioo_mem_nhdsGT (div_pos (mul_pos hε hD') (show 0 < M+1 by positivity))] with h hu hh hh'
  intro x hx hn hi y hy ht
  have hdh : r*h < D := by rw [mul_comm];exact (lt_div_iff₀ hr).mp hh.2
  have hmh : M*h ≤ ε*D := by linarith [(lt_div_iff₀ (by positivity)).mp hh'.2,hh.1]
  refine (hu y hy D hD ?_).trans ((div_le_iff₀ hD').mpr ?_)
  · intro i v hv
    linarith [hd x hx hn hi i v hv,dist_triangle x y (c.ξ (B.a i v)),dist_comm y x]
  nlinarith [mul_le_mul_of_nonneg_right hmh hh.1.le]

theorem slow_program (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (b : CollarWave.Band f Ω E δ R) {ρ : ℝ} (hρ : 0 < ρ)
    {W : List (Leg q.levels)} (hs : H₀ ⊆ q.levels) (hw : Covers W H₀) (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ closure Ω, x ∉ inlet c → ¬ Incident B H₀ ρ x →
      ∀ v ∈ (W.map (q.run e a b h)).reverse, ∀ y ∈ closure Ω,
        dist y x ≤ r*h → ‖v.flow.Z y‖ ≤ ε*h := by
  classical
  have hh := (W.toFinset.finite_toSet.eventually_all).mpr fun l hl =>
    slow_leg q e a b hρ hs l (hw _ (List.mem_toFinset.mp hl)) hr hε
  filter_upwards [hh] with h hu
  intro x hx hn hi v hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
  exact hu _ (List.mem_toFinset.mpr hl) _ hx hn hi

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.CollarWave SingleControl.Pulse.Cartesian
open WavePacket WavePacket.Word
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ E N : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {m : Cut.OutwardLift p Y}
  {r t ε δ h u d θ L R T A : ℝ} {f : Frame L} {U K H₀ : Set ℝ} {I : Law p}
  {B : Inlet.Band p t} {q : Window B U u} {F : Finset (Probe I)}
  {e : Persistent dom B F U} {a : Aligned f c θ} {b : CollarWave.Band f Ω E δ R}
  {W : List (Leg q.levels)} {x y : Plane}

theorem travel_times (dom : Domain Ω Γ) (p : Densities c) {I : Law p} (P : Coeff I) (hT : 0 < T) :
    travel dom p (times T P) = travel dom p P * T := by
  induction P with
  | nil => simp [travel,times]
  | cons k P ih =>
    simp only [times,List.map_cons,travel,List.sum_cons,abs_mul,abs_of_pos hT] at ih ⊢
    rw [ih]
    ring

theorem off_wave (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (b : CollarWave.Band f Ω E δ R) {ρ : ℝ} (hρ : 0 < ρ)
    {W : List (Leg q.levels)} (hs : H₀ ⊆ q.levels) (hw : Covers W H₀) (hr : 0 < r) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ closure Ω, x ∉ inlet c → ¬ Incident B H₀ ρ x →
      let V := (W.map (q.run e a b h)).reverse
      (∀ v ∈ V, ∀ z ∈ frontier Ω, z ∈ ball x (r*h) → v.g.ψ z = 0) →
      Walk (-1) (closure Ω ∩ ball x (r*h)) V x (waves V x) := by
  let k := r/(W.length+1)
  have hk : 0 < k := by unfold k; positivity
  have hle : (W.length:ℝ)*k < r := by
    rw [show r = k*(W.length+1) from (div_mul_cancel₀ _ (by positivity)).symm]
    linarith
  filter_upwards [slow_program q e a b hρ hs hw hr hk,eventually_small] with h hu hh
  intro x hx hn hi V hv
  refine ball_walk dom (mul_nonneg hk.le hh.1.le) ?_ hx hv (hu x hx hn hi)
  simp only [V,List.length_reverse,List.length_map,dist_self,zero_add,← mul_assoc]
  exact mul_lt_mul_of_pos_right hle hh.1

theorem off_band {ρ : ℝ} (ht : Trimmed m N r) (hA : 0 < A)
    (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (b : CollarWave.Band f Ω E δ R) (hρ : 0 < ρ)
    {W : List (Leg q.levels)} (hs : H₀ ⊆ q.levels) (hw : Covers W H₀) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ Cut.initial m.flow (closure Ω) (A*h), x ∉ N →
      ¬ Incident B H₀ ρ x →
      ∃ y, Walk (-1) (inlet c)ᶜ (W.map (q.run e a b h)).reverse x y ∧ dist y x ≤ h ∧
        ∀ {J : Law p} (P : Coeff J) (T : ℝ), 0 < T → travel dom p P * T ≤ r*A →
          shortTracks dom p h (inlet c)ᶜ (times T P) y := by
  have hr := ht.1
  have hp : 0 < r*A := by positivity
  filter_upwards [ht.scale hA,off_wave q e a b hρ hs hw (lt_min hp zero_lt_one),eventually_small]
    with h hd hv hh
  intro x hx hn hi
  have hxd := hd x hx hn
  have hh' := hh.1
  have hbd : ∀ z, dist z x ≤ 2*(r*A)*h → z ∉ inlet c := by
    intro z hz hz'
    linarith [hxd z hz',dist_comm x z,show 0 < r*A*h by positivity]
  have hn' := hbd x (by rw [dist_self];positivity)
  have he : ball x (min (r*A) 1 * h) ⊆ (inlet c)ᶜ := by
    intro z hz
    apply hbd
    exact (mem_ball.mp hz).le.trans (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (by linarith : r*A ≤ 2*(r*A))) hh'.le)
  have hw' := hv x (Cut.initial_sub m.flow (mul_pos hA hh').le hx) hn' hi
    (fun v _ z hz hm => by
      have he' := (wave_weighted (a₀ := a) (B := B) (ho := isOpen_Ioo)
        (hi := q.sub.trans e.inside) b v).2.2 z hz
        (fun h' => he hm (image_mono Ioo_subset_Icc_self h'))
      exact neg_eq_zero.mp he')
  have hy := (mem_ball.mp hw'.ends.2.2).le
  refine ⟨_,hw'.mono (inter_subset_right.trans he),hy.trans ?_,?_⟩
  · exact mul_le_of_le_one_left hh'.le (min_le_right _ _)
  intro J P T hT hP
  apply traces_mono (traces_distance dom p (times T P) hh' _)
  intro z hz
  rw [Set.mem_ofPred_eq,travel_times dom p P hT] at hz
  apply hbd
  refine (dist_triangle _ _ _).trans ((add_le_add hz hy).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [min_le_left (r*A) 1]) hh'.le

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.CollarWave SingleControl.Pulse.Cartesian
open WavePacket WavePacket.Word
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ E N : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {m : Cut.OutwardLift p Y}
  {r t ε δ h u d θ L R T A : ℝ} {f : Frame L} {U K H₀ : Set ℝ} {I : Law p}
  {B : Inlet.Band p t} {q : Window B U u} {F : Finset (Probe I)}
  {e : Persistent dom B F U} {a : Aligned f c θ} {b : CollarWave.Band f Ω E δ R}
  {W : List (Leg q.levels)} {x y : Plane}

variable {V D : Set Plane} {w : Wall L U} {P : Coeff I}

theorem barrier_probes (hB : Barrier Ω V D) (dom : Domain Ω Γ)
    (hreg : interior (closure Ω) = Ω)
    (hw : ∀ l ∈ P, ∀ z ∈ frontier Ω, z ∈ V → l.1.s.ψ z = 0)
    (hx : x ∉ D) (hs : shortTracks dom p h V P x) :
    shortTracks dom p h Dᶜ P x := by
  induction P generalizing x with
  | nil => exact hx
  | cons v P ih =>
    obtain ⟨l,r⟩ := v
    have he := hB.leg dom hreg (s := l.s) (motion dom p l)
      (hw _ List.mem_cons_self) hx (T := r*h) hs.1
    have hm := he _ (right_mem_Icc.mpr zero_le_one)
    rw [mul_one] at hm
    exact ⟨he,ih (fun v hv => hw v (List.mem_cons_of_mem _ hv)) hm hs.2⟩


end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.CollarWave SingleControl.Pulse.Cartesian
open WavePacket WavePacket.Word
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ E N : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {m : Cut.OutwardLift p Y}
  {r t ε δ h u d θ L R T A : ℝ} {f : Frame L} {U K H₀ : Set ℝ} {I : Law p}
  {B : Inlet.Band p t} {q : Window B U u} {F : Finset (Probe I)}
  {e : Persistent dom B F U} {a : Aligned f c θ} {b : CollarWave.Band f Ω E δ R}
  {W : List (Leg q.levels)} {x y : Plane}

open SingleControl.Separate

theorem all_probe_ends
    (F : Finset (Probe I)) :
    ∃ V, Ends c V ∧ ∀ k ∈ F, ∀ x ∈ frontier Ω, x ∈ V → k.s.ψ x = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨univ,⟨isOpen_univ,mem_univ _,mem_univ _⟩,by simp⟩
  | @insert k F _ ih =>
    obtain ⟨V,hv,hu⟩ := ih
    obtain ⟨D,hd,hh⟩ := k.ends
    refine ⟨V ∩ D,hv.inter hd,?_⟩
    intro j hj x hx he
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hh _ hx he.2
    exact hu _ hj _ hx he.1

/-- A single height band suffices for every wave program, independent of
its length, frequencies, coefficients, and physical scale. -/
theorem all_wave_ends (q : Window B U u) (e : Persistent dom B F U)
    (a : Aligned f c θ) (b : CollarWave.Band f Ω E δ R) :
    ∃ V, Ends c V ∧ ∀ v : Action (q.wall e a) f Ω,
      ∀ x ∈ frontier Ω, x ∈ V → v.g.ψ x = 0 := by
  let K := Icc 0 c.L ∩ {y | B.low ≤ p.u y}
  have hc : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const p.smooth_u.continuous)
  have hi : K ⊆ Ioo 0 c.L := fun _ hy =>
    Inlet.positive_preimage p (B.positive.trans_le hy.2) rfl
  refine ⟨_,ends_of_support c hc hi,?_⟩
  intro v x hx hn
  have hw := wave_weighted (a₀ := a) (B := B) (ho := isOpen_Ioo)
    (hi := q.sub.trans e.inside) b v
  apply neg_eq_zero.mp
  change (flipped v).ψ x = 0
  by_cases hs : x ∈ c.ξ '' Ioo 0 c.L
  · obtain ⟨y,hy,rfl⟩ := hs
    have hu : p.u y ∉ q.levels := fun h => hn ⟨y,⟨Ioo_subset_Icc_self hy,
      (e.inside (q.sub h)).1.le⟩,rfl⟩
    refine (hw.2.1 y hy).trans ?_
    have hz : v.coeff (p.u y) = 0 := (level v).vanish hu
    change p.u y ^ 2 * (I.φ y * v.coeff (p.u y)) = 0
    rw [hz,mul_zero,mul_zero]
  exact hw.2.2 x hx hs

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.CollarWave SingleControl.Pulse.Cartesian
open WavePacket WavePacket.Word
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ E N : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {m : Cut.OutwardLift p Y}
  {r t ε δ h u d θ L R T A : ℝ} {f : Frame L} {U K H₀ : Set ℝ} {I : Law p}
  {B : Inlet.Band p t} {q : Window B U u} {F : Finset (Probe I)}
  {e : Persistent dom B F U} {a : Aligned f c θ} {b : CollarWave.Band f Ω E δ R}
  {W : List (Leg q.levels)} {x y : Plane}

/-- Choose all constants before the cut duration, probe weights, or
wave list. The same proof then applies to either cut. -/
structure OutsideData (m : Cut.OutwardLift p Y) (q : Window B U u)
    (e : Persistent dom B F U) (a : Aligned f c θ) (r : ℝ) where
  V : Set Plane
  N : Set Plane
  d : ℝ
  k : ℝ
  width : 0 < d
  thick : ∀ x ∈ N, ball x d ⊆ V
  middle : Trimmed m N r
  ends : EndClear m k
  bound : 4*r ≤ k
  wave : ∀ v : Action (q.wall e a) f Ω, ∀ x ∈ frontier Ω, x ∈ V → v.g.ψ x = 0
  probe : ∀ k ∈ F, ∀ x ∈ frontier Ω, x ∈ V → k.s.ψ x = 0

theorem outside_data {k : ℝ} (hc : EndClear m k)
    (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (b : CollarWave.Band f Ω E δ R) :
    ∃ r > 0, Nonempty (OutsideData m q e a r) := by
  obtain ⟨V,hv,hs⟩ := all_wave_ends q e a b
  obtain ⟨D,hd,hp⟩ := all_probe_ends F
  obtain ⟨N,hn,d,h₁,h₂⟩ := (hv.inter hd).uniform
  obtain ⟨s,hs'⟩ := trimmed dom m hn.op hn.first hn.last
  let r := min s (k/4)
  have hr : 0 < r := lt_min hs'.1 (div_pos hc.1 (by norm_num))
  refine ⟨r,hr,⟨V ∩ D,N,d,k,h₁,h₂,⟨hr,?_⟩,hc,?_,fun v x hx h => hs v x hx h.1,
    fun j hj x hx h => hp j hj x hx h.2⟩⟩
  · filter_upwards [hs'.2,eventually_small] with d hv hh
    intro x hx h y hy
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (by norm_num : (0:ℝ) ≤ 4)) hh.1.le).trans (hv x hx h y hy)
  · linarith [show r ≤ k/4 from min_le_right _ _]

theorem OutsideData.near (o : OutsideData m q e a r) (b : CollarWave.Band f Ω E δ R)
    (hA : 0 < A) {ρ : ℝ} (hρ : 0 < ρ) (hs : H₀ ⊆ q.levels) (hw : Covers W H₀) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ Cut.initial m.flow (closure Ω) (A*h), x ∉ inlet c →
      x ∈ o.N → ¬ Incident B H₀ ρ x →
      ∃ y, Walk (-1) (inlet c)ᶜ (W.map (q.run e a b h)).reverse x y ∧ dist y x ≤ h ∧
        ∀ (P : Coeff I), (∀ l ∈ P, l.1 ∈ F) → ∀ T > 0, travel dom p P * T ≤ r*A →
          shortTracks dom p h (inlet c)ᶜ (times T P) y := by
  have hr := o.middle.1
  have hp : 0 < r*A := mul_pos hr hA
  have hf := off_wave q e a b hρ hs hw (lt_min hp zero_lt_one)
  filter_upwards [o.ends.barrier dom hA hr o.bound,hf,
    Ioo_mem_nhdsGT (div_pos o.width (show 0 < 3*(r*A) by positivity))] with h hb ht hh
  intro x hx hn hN hi
  let V := ball x (3*(r*A)*h)
  obtain ⟨D,hD,hc,hd⟩ := hb x hx hn
  have hv : V ⊆ o.V := (ball_subset_ball
    (by rw [mul_comm];exact ((lt_div_iff₀ (by positivity)).mp hh.2).le)).trans (o.thick x hN)
  have hh' := hh.1
  have hm : min (r*A) 1 * h ≤ r*A*h := mul_le_mul_of_nonneg_right (min_le_left _ _) hh'.le
  have hsub : ball x (min (r*A) 1 * h) ⊆ V := ball_subset_ball (by nlinarith)
  let Z := (W.map (q.run e a b h)).reverse
  have hw' : ∀ v ∈ Z, ∀ z ∈ frontier Ω, z ∈ V → v.g.ψ z = 0 :=
    fun v _ z hz hm => o.wave v z hz (hv hm)
  have h₀ := ht x (Cut.initial_sub m.flow (mul_pos hA hh').le hx) hn hi
    (fun v h z hz hm => hw' v h z hz (hsub hm))
  have h₁ := h₀.mono (inter_subset_right.trans hsub)
  have h₂ := walk_of_sweep (hD.waves dom b.regular hw' hd (sweep_of_walk h₁))
  have hy := (mem_ball.mp h₀.ends.2.2).le
  refine ⟨waves Z x,h₂.mono (compl_subset_compl.mpr hc),
    hy.trans (mul_le_of_le_one_left hh'.le (min_le_right _ _)),?_⟩
  intro P hP T hT ht'
  have hprobes : ∀ l ∈ times T P, ∀ z ∈ frontier Ω, z ∈ V → l.1.s.ψ z = 0 := by
    intro l hl z hz hm'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    exact o.probe j.1 (hP j hj) z hz (hv hm')
  refine traces_mono ?_ (compl_subset_compl.mpr hc)
  apply barrier_probes hD dom b.regular hprobes h₂.ends.2
  apply traces_mono (traces_distance dom p (times T P) hh' _)
  intro z hz
  rw [Set.mem_ofPred_eq,travel_times dom p P hT] at hz
  apply mem_ball.mpr
  refine (dist_triangle _ (waves Z x) _).trans_lt ?_
  have he : dist (waves Z x) x ≤ r*A*h := hy.trans hm
  nlinarith [mul_le_mul_of_nonneg_right ht' hh'.le,mul_pos hp hh']

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.CollarWave SingleControl.Pulse.Cartesian
open WavePacket WavePacket.Word
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ E N : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {m : Cut.OutwardLift p Y}
  {r t ε δ h u d θ L R T A : ℝ} {f : Frame L} {U K H₀ : Set ℝ} {I : Law p}
  {B : Inlet.Band p t} {q : Window B U u} {F : Finset (Probe I)}
  {e : Persistent dom B F U} {a : Aligned f c θ} {b : CollarWave.Band f Ω E δ R}
  {W : List (Leg q.levels)} {x y : Plane}

/-- The same coefficient bound r works for every word, every positive
cut factor and every probe list from the given finite family. -/
theorem outside (o : OutsideData m q e a r) (b : CollarWave.Band f Ω E δ R)
    (hc : Cut.Clears m) (hA : 0 < A) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : H₀ ⊆ q.levels) (hw : Covers W H₀) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ Cut.initial m.flow (closure Ω) (A*h),
      ¬ Incident B H₀ ρ x →
      ∃ y, Walk (-1) (inlet c)ᶜ (W.map (q.run e a b h)).reverse x y ∧ dist y x ≤ h ∧
        ∀ (P : Coeff I), (∀ l ∈ P, l.1 ∈ F) → ∀ T > 0, travel dom p P * T ≤ r*A →
          shortTracks dom p h (inlet c)ᶜ (times T P) y := by
  filter_upwards [o.near b hA hρ hs hw,off_band o.middle hA q e a b hρ hs hw,eventually_small]
    with h he hm hh
  intro x hx hi
  by_cases hn : x ∈ o.N
  · exact he x hx (hc _ (mul_pos hA hh.1) hx) hn hi
  obtain ⟨y,h₁,h₂,h₃⟩ := hm x hx hn hi
  exact ⟨y,h₁,h₂,fun P _ => h₃ P⟩

theorem outside_list (o : OutsideData m q e a r) (b : CollarWave.Band f Ω E δ R)
    (hc : Cut.Clears m) (hA : 0 < A) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : H₀ ⊆ q.levels) (hw : Covers W H₀)
    (P : Coeff I) (hp : ∀ l ∈ P, l.1 ∈ F) (hT : 0 < T)
    (ht : travel dom p P * T ≤ r*A) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ Cut.initial m.flow (closure Ω) (A*h),
      ¬ Incident B H₀ ρ x →
      ∃ y, Walk (-1) (inlet c)ᶜ (W.map (q.run e a b h)).reverse x y ∧ dist y x ≤ h ∧
        shortTracks dom p h (inlet c)ᶜ (times T P) y := by
  filter_upwards [outside o b hc hA hρ hs hw] with _ hu
  intro x hx hi
  obtain ⟨y,h₁,h₂,h₃⟩ := hu x hx hi
  exact ⟨y,h₁,h₂,h₃ P hp T hT ht⟩

end

end SingleControl.SignedRealization
