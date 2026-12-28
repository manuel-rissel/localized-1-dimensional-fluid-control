module
public import SingleControl.SignedRealizationKick

/-! # Differentials along prescribed signed wall motions -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization

section
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff
open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl SingleControl.CollarWave

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t} {I : Law p}


variable {z : Scale L}
theorem signed_derivative (I : Law p) (a : Aligned f c θ) (B : Inlet.Band p t)
    (ho : IsOpen U) (hs : U ⊆ Ioo B.low B.high) (i : Inlet.Fibre p t) (hu : u ∈ U) :
    deriv (I.wall a B ho hs).q (Aligned.branch θ B i u) = deriv p.u (B.a i u) :=
  a.derivative B ho hs i hu

theorem boundary_push (a : Aligned f c θ) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) (P : Projection (I.wall a B ho hs) z f R)
    (hz : (I.wall a B ho hs).Matches z K) (hr : 0 < R)
    (X : Plane → Plane) (i : Inlet.Fibre p t) (hu : u ∈ K) (hk : K ⊆ U) :
    P.push X (c.ξ (B.a i u)) = B.probe i (Separate.components c (fun x => vector (X x))) u := by
  have h := Ioo_subset_Icc_self (Aligned.interior B i (hs (hk hu)))
  have he := P.push_at hr X (Aligned.branch θ B i u)
  rw [hz _ ((signed_speed I a B ho hs i (hk hu)).symm ▸ hu),
    signed_derivative I a B ho hs i (hk hu),Aligned.branch,a.point _ h,a.normal _ h] at he
  exact he

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Law p} {F : Finset (Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate
abbrev Coeff (I : Law p) := List (Probe I × ℝ)
variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

def times (h : ℝ) (b : Coeff I) : Coeff I := b.map fun m => (m.1,m.2*h)

def probeFlow (dom : Domain Ω Γ) (p : Densities c) {I : Law p} (k : Probe I) :=
  Switched.generator (motion dom p k) le_rfl

def probeWalk (dom : Domain Ω Γ) (p : Densities c) {I : Law p} (h : ℝ) (b : Coeff I) :=
  walk dom p (times h b)

def shortTracks (dom : Domain Ω Γ) (p : Densities c) {I : Law p} (h : ℝ) (D : Set Plane) :
    Coeff I → Plane → Prop
  | [], x => x ∈ D
  | (k,r) :: b, x =>
      (∀ s ∈ Icc (0:ℝ) 1, shortPath (probeFlow dom p k) r h x s ∈ D) ∧
      shortTracks dom p h D b ((motion dom p k).Φ (r*h) x)

def travel (dom : Domain Ω Γ) (p : Densities c) {I : Law p} (b : Coeff I) : ℝ :=
  (b.map fun m => |m.2| * (motion dom p m.1).bounded.choose).sum

theorem travel_nonneg (dom : Domain Ω Γ) (p : Densities c) {I : Law p} (b : Coeff I) :
    0 ≤ travel dom p b := by
  induction b with
  | nil => exact le_rfl
  | cons e b ih =>
    simp only [travel,List.map_cons,List.sum_cons]
    exact add_nonneg (mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans
      ((motion dom p e.1).bounded.choose_spec 0))) ih

theorem traces_mono (he : shortTracks dom p h D b x) (hs : D ⊆ G) :
    shortTracks dom p h G b x := by
  induction b generalizing x with
  | nil => exact hs he
  | cons e b ih =>
    rcases e with ⟨k,r⟩
    exact ⟨fun s ht => hs (he.1 s ht),ih he.2⟩

theorem traces_end (he : shortTracks dom p h D b x) : probeWalk dom p h b x ∈ D := by
  induction b generalizing x with
  | nil => exact he
  | cons e b ih =>
    rcases e with ⟨k,r⟩
    exact ih he.2

theorem traces_inter (he : shortTracks dom p h D b x) (hf : shortTracks dom p h G b x) :
    shortTracks dom p h (D ∩ G) b x := by
  induction b generalizing x with
  | nil => exact ⟨he,hf⟩
  | cons e b ih =>
    rcases e with ⟨k,r⟩
    exact ⟨fun s ht => ⟨he.1 s ht,hf.1 s ht⟩,ih he.2 hf.2⟩

theorem traces_distance (dom : Domain Ω Γ) (p : Densities c) {I : Law p} (b : Coeff I)
    (hh : 0 < h) (x : Plane) :
    shortTracks dom p h {y | dist y x ≤ travel dom p b*h} b x := by
  induction b generalizing x with
  | nil => simp [shortTracks,travel]
  | cons e b ih =>
    rcases e with ⟨k,r⟩
    have hd {s} (hs : s ∈ Icc (0:ℝ) 1) := short_dist (probeFlow dom p k) r hh x hs
    have he := hd (right_mem_Icc.mpr zero_le_one)
    rw [short_end] at he
    have hle := mul_nonneg (travel_nonneg dom p b) hh.le
    rw [shortTracks]
    refine ⟨fun s hs => (hd hs).trans ?_,traces_mono (ih _) ?_⟩
    · simp only [travel,List.map_cons,List.sum_cons,add_mul]
      exact le_add_of_nonneg_right hle
    intro y hy
    simp only [Set.mem_ofPred_eq,travel,List.map_cons,List.sum_cons,add_mul]
    rw [add_comm]
    exact (dist_triangle _ _ _).trans (add_le_add hy he)

theorem traces_clear (ht : ∀ m ∈ b, 0 < m.2) (hh : 0 < h)
    (he : ∀ x ∈ D, shortTracks dom p h (Reversal.inlet c)ᶜ b x) :
    path_clear dom p D (times h b) := by
  induction b generalizing D with
  | nil => trivial
  | cons e b ih =>
    rcases e with ⟨k,r⟩
    have hr : 0 < r*h := mul_pos (ht (k,r) List.mem_cons_self) hh
    refine ⟨?_,ih (fun m hm => ht m (List.mem_cons_of_mem _ hm)) ?_⟩
    · intro x hx s hs
      have h₀ := (he x hx).1 (s/(r*h))
        ⟨div_nonneg hs.1 hr.le,(div_le_one hr).mpr hs.2⟩
      rw [shortPath,mul_div_cancel₀ _ hr.ne'] at h₀
      exact h₀
    rintro y ⟨x,hx,rfl⟩
    exact (he x hx).2

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Law p} {F : Finset (Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

def vectors (dom : Domain Ω Γ) (B : Inlet.Band p t) (i : Inlet.Fibre p t) (u : ℝ)
    (b : Coeff I) : List Plane :=
  b.map fun m => (-m.2) • B.probe i (V dom p m.1) u

theorem partial_head (v : Plane) (L : List Plane) (hs : s ∈ Icc (0:ℝ) 1) :
    PacketCut.Partial (v :: L) (s • v) :=
  Or.inr ⟨[],v,L,s,rfl,hs,by simp⟩

theorem partial_cons (v : Plane) {L : List Plane} (h : PacketCut.Partial L y) :
    PacketCut.Partial (v :: L) (v + y) := by
  rcases h with h | ⟨a,b,c,r,rfl,hr,rfl⟩
  · exact Or.inl (by simp [h])
  exact Or.inr ⟨v :: a,b,c,r,rfl,hr,by simp [add_assoc]⟩

def nearPath (P : Projection w z f R) (h T ε : ℝ) (y : Plane) (L : List Plane) : Set Plane :=
  {x | ∃ v, PacketCut.Partial L v ∧ dist (P.scaled h x) (y + T • v) ≤ ε}

def ProbeFollows (dom : Domain Ω Γ) (p : Densities c) {I : Law p} (P : Projection w z f R)
    (h T ε : ℝ) (x : Plane) (b : Coeff I) (L : List Plane) :=
  shortTracks dom p h (nearPath P h T ε (P.scaled h x) L) (times T b) x ∧
    dist (P.scaled h (probeWalk dom p h (times T b) x)) (P.scaled h x + T • L.sum) ≤ ε

theorem follows_cons {P : Projection w z f R} {k : Probe I} {v : Plane} {L' : List Plane}
    (he : 0 < ε)
    (h₁ : ∀ s ∈ Icc (0:ℝ) 1,
      dist (P.scaled h (shortPath (probeFlow dom p k) (r*T) h x s))
        (P.scaled h x + T • (s • v)) ≤ ε/2)
    (h₂ : ProbeFollows dom p P h T (ε/2) ((motion dom p k).Φ (r*T*h) x) b L') :
    ProbeFollows dom p P h T ε x ((k,r) :: b) (v :: L') := by
  let x' := (motion dom p k).Φ (r*T*h) x
  have hd : dist (P.scaled h x') (P.scaled h x + T • v) ≤ ε/2 := by
    have h := h₁ _ (right_mem_Icc.mpr zero_le_one)
    rw [short_end,one_smul] at h
    exact h
  have hi (y u : Plane) (hy : dist y (P.scaled h x' + T • u) ≤ ε/2) :
      dist y (P.scaled h x + T • (v+u)) ≤ ε := by
    rw [smul_add,← add_assoc]
    have hh := dist_triangle y (P.scaled h x' + T • u) (P.scaled h x + T • v + T • u)
    rw [dist_add_right] at hh
    linarith
  refine ⟨⟨?_,traces_mono h₂.1 ?_⟩,?_⟩
  · exact fun s hs => ⟨_,partial_head v L' hs,(h₁ s hs).trans (half_le_self he.le)⟩
  · rintro q ⟨w,hw,hq⟩
    exact ⟨v+w,partial_cons _ hw,hi _ _ hq⟩
  · rw [List.sum_cons]
    exact hi _ _ h₂.2

theorem follows_nil (dom : Domain Ω Γ) (p : Densities c) {I : Law p} (P : Projection w z f R)
    (h T : ℝ) (he : 0 < ε) (x : Plane) : ProbeFollows dom p P h T ε x ([] : Coeff I) [] := by
  refine ⟨?_,?_⟩
  · exact ⟨0,PacketCut.partial_zero [],by simpa using he.le⟩
  simp [probeWalk,times,walk,he.le]

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Law p} {F : Finset (Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {ho : IsOpen U} {hs : U ⊆ Ioo B.low B.high}
  {a : Aligned f c θ} {P : Projection (I.wall a B ho hs) z f R}

theorem below_eventually (M : ℝ) (hr : 0 < r) : ∀ᶠ h : ℝ in 𝓝[>] 0, M*h < r := by
  have ht : Tendsto (fun h => M*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul M
  exact ht.eventually (gt_mem_nhds hr)

theorem probe_push (hr : 0 < R) (hz : (I.wall a B ho hs).Matches z K) (hk : K ⊆ U)
    (dom : Domain Ω Γ) (k : Probe I) (i : Inlet.Fibre p t) (hu : u ∈ K) :
    P.push (motion dom p k).Z (c.ξ (B.a i u)) = -B.probe i (V dom p k) u := by
  rw [boundary_push a ho hs P hz hr _ _ hu hk,Inlet.Band.probe,
    motion_components dom p k (Aligned.interior B i (hs (hk hu)))]
  simp [Inlet.Band.probe]

theorem probe_expansion (band : Band f Ω E δ R) (hz : (I.wall a B ho hs).Matches z K)
    (hk : K ⊆ U) (dom : Domain Ω Γ) (T : ℝ) (b : Coeff I)
    (P : Projection (I.wall a B ho hs) z f R) (he : 0 < ε) :
    ∃ ρ > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, ∀ u ∈ K, ∀ x,
      dist x (c.ξ (B.a i u)) ≤ ρ →
      ProbeFollows dom p P h T ε x b (vectors dom B i u b) := by
  induction b generalizing ε with
  | nil =>
    exact ⟨1,zero_lt_one,Eventually.of_forall (fun _ _ _ _ x _ => follows_nil dom p P _ _ he x)⟩
  | cons m b ih =>
    rcases m with ⟨k,r⟩
    obtain ⟨ρ,hρ,ht⟩ := ih (half_pos he)
    let g := probeFlow dom p k
    obtain ⟨ρ',hρ',ht'⟩ := P.expansion band g (motion dom p k).smooth (r*T) (half_pos he)
    refine ⟨min ρ' (ρ/2),lt_min hρ' (half_pos hρ),?_⟩
    filter_upwards [eventually_small,ht,ht',
      below_eventually (|r*T| * (motion dom p k).bounded.choose) (half_pos hρ)]
      with h hh h₀ h₁ h₂
    intro i u hu x hx
    have hξ := (c.frontier_mem dom (Or.inl (Ioo_subset_Icc_self
      (Aligned.interior B i (hs (hk hu)))))).1
    apply follows_cons he
    · intro s hs'
      have h₃ := h₁ _ hξ x (hx.trans (min_le_left _ _)) s hs'
      rw [probe_push (P := P) band.positive hz hk dom k i hu] at h₃
      simpa only [smul_smul,smul_neg,neg_smul,neg_neg,mul_comm,mul_left_comm,mul_assoc] using h₃
    · apply h₀ _ _ hu
      have h₃ := short_dist g (r*T) hh.1 x (right_mem_Icc.mpr zero_le_one)
      rw [short_end] at h₃
      exact (dist_triangle _ x _).trans ((add_le_add (h₃.trans h₂.le) (hx.trans
        (min_le_right _ _))).trans_eq (add_halves _))

theorem cut_expansion (band : Band f Ω E δ R) (hz : (I.wall a B ho hs).Matches z K)
    (hk : K ⊆ U) (dom : Domain Ω Γ) (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y)
    (P : Projection (I.wall a B ho hs) z f R) (T r : ℝ) (he : 0 < ε) :
    ∃ ρ > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, ∀ u ∈ K, ∀ x,
      dist x (c.ξ (B.a i u)) ≤ ρ → ∀ s ∈ Icc (0:ℝ) 1,
      dist (P.scaled h (shortPath m.flow (r*T) h x s))
        (P.scaled h x + T • s • r • B.Xtest i (Separate.Y dom p) u) ≤ ε := by
  obtain ⟨ρ,hρ,ht⟩ := P.expansion band m.flow m.smooth (r*T) he
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [ht] with h h₁
  intro i u hu x hx s hs'
  have hξ := (c.frontier_mem dom (Or.inl (Ioo_subset_Icc_self
    (Aligned.interior B i (hs (hk hu)))))).1
  rw [Signed.cut_test dom hY m B i (hs (hk hu)),← boundary_push a ho hs P hz
    band.positive m.Z i hu hk]
  simpa only [smul_smul,mul_comm,mul_left_comm,mul_assoc] using h₁ _ hξ x hx s hs'

end

end SingleControl.SignedRealization
