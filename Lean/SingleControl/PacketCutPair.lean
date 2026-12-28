module
public import SingleControl.PacketCutChain
public import SingleControl.PacketCutHam
import Mathlib.Tactic.Linarith

/-! # Two successive Hamiltonians and the inverse concatenation -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open Set WavePacket WavePacket.Word

variable {U K : Set ℝ} {J : Type} {w : J → ℝ → ℝ} {j : J}
  {F G : List (Leg U)} {b z y : Pt} {A κ d R T S ε c : ℝ} {H L : Ham}

def Active (K : Set ℝ) (w : J → ℝ → ℝ) (j : J) (H : Ham) (d κ T ε c : ℝ)
    (F : List (Leg U)) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ W : List (Leg U), F = tiles W n ∧ Motion K w j H d κ T ε c n W

theorem Compiled.forward (h : Compiled K w j H d κ T ε F) : Active K w j H d κ T ε 1 F := by
  obtain ⟨n,hn,W,rfl,hf,_⟩ := h
  exact ⟨n,hn,W,rfl,hf⟩

theorem Compiled.backward (h : Compiled K w j H d κ T ε F) :
    Active K w j H d κ T ε (-1) (inverse F) := by
  obtain ⟨n,hn,W,rfl,_,hb⟩ := h
  exact ⟨n,hn,inverse W,inverse_tiles _ _,hb⟩

theorem Active.run {k : ℝ} (h : Active K w j H d k T ε c F) (hl : Localized H A d R)
    (ha : A < Real.pi) (hr : R ≤ 2) (hk : 0 < κ) (hkd : κ ≤ d)
    (ht : 0 < T) (he : ε ∈ Ioo (0:ℝ) 1) (i : J) {t : ℝ} (ht' : t ∈ K)
    (hz : κ ≤ z.2) (hlo : k ≤ κ) (_hp : 0 < k) (heκ : ε < κ/2) :
    ∃ (y : Pt) (u : ℝ → Pt), Route (w i t,t) {p | κ/2 < p.2 ∧ dist p z ≤ 11} F z y ∧
      u 0 = z ∧ (∀ s, HasDerivAt u ((if w i t = w j t then c else 0) • field H (u s)) s) ∧
      (w i t ≠ w j t → ∀ s, u s = z) ∧ dist y (u T) < ε := by
  obtain ⟨n,hn,W,rfl,hm⟩ := h
  obtain ⟨u,h₀,hu,hfix,hpath⟩ := hm i t ht' z (hlo.trans hz)
  rw [min_eq_left (hlo.trans hkd)] at hpath
  obtain ⟨y,hy,hy'⟩ := flatten hpath ht hn he.1 (by rw [h₀]; linarith)
  rw [h₀] at hy
  refine ⟨y,u,route_enlarge hy ?_,h₀,hu,hfix,hy'⟩
  rintro p ⟨_,s,hs⟩
  have hd := excursion hl ha (hk.trans_le hkd) hr hu s
  rw [h₀] at hd
  have hlow : κ ≤ (u s).2 := by
    rcases confines hl ha hu with h | ⟨m,h⟩
    · rwa [h s,h₀]
    have hh := (h s).2.1
    simp only [Prod.snd_sub,turn,sub_zero] at hh
    exact hkd.trans hh.le
  have hclose := (abs_le.mp (coords hs.le).2).1
  exact ⟨by linarith,(dist_triangle _ (u s) _).trans (by linarith [he.2])⟩

theorem pair_route (h : Route b {p | κ/2 < p.2 ∧ dist p z ≤ 11} F z y)
    {q : Pt} (g : Route b {p | κ/2/2 < p.2 ∧ dist p y ≤ 11} G y q) (hk : 0 < κ) :
    Route b {p | κ/4 < p.2 ∧ dist p z ≤ 22} (F++G) z q := by
  refine (route_enlarge h ?_).append (route_enlarge g ?_)
  · rintro p ⟨hp,hp'⟩
    exact ⟨by linarith,by linarith⟩
  · rintro p ⟨hp,hp'⟩
    exact ⟨by linarith,(dist_triangle _ y _).trans (by linarith [(route_end h).2])⟩

/-- This compilation certificate retains the two meshes so one can
use full clock estimates as well as the concatenated lists. -/
def Pair (K : Set ℝ) (w : J → ℝ → ℝ) (j : J) (H L : Ham)
    (A d R κ T ε : ℝ) (W : List (Leg U)) : Prop :=
  Localized H A d R ∧ Localized L A d R ∧ A < Real.pi ∧ R ≤ 2 ∧
  0 < κ ∧ κ ≤ d ∧ 0 < T ∧ ε ∈ Ioo (0:ℝ) 1 ∧ ε < κ/4 ∧
  ∃ F G, W = F ++ G ∧ Compiled K w j H d (κ/2) T ε F ∧ Compiled K w j L d (κ/2) 1 ε G

theorem Pair.run (h : Pair K w j H L A d R κ T ε F) (i : J) {t : ℝ} (ht' : t ∈ K)
    (hz : κ ≤ z.2) :
    Passage (w i t,t) F z κ (fun y =>
      (w i t = w j t → Result H L T ε z y) ∧ (w i t ≠ w j t → dist y z < 2*ε)) := by
  obtain ⟨hl,hl',ha,hr,hk,hkd,ht,he,hes,F,G,rfl,hF,hG⟩ := h
  obtain ⟨q,u,hq,h₀,hu,hfu,he₁⟩ := hF.forward.run hl ha hr hk hkd ht he i ht' hz
    (by linarith) (half_pos hk) (by linarith)
  obtain ⟨p,v,hp,h₁,hv,hfv,he₂⟩ := hG.forward.run hl' ha hr (half_pos hk) (by linarith)
    zero_lt_one he i ht' (route_end hq).1.le le_rfl (half_pos hk) (by linarith)
  refine ⟨p,pair_route hq hp hk,fun heq =>
    ⟨u,v,⟨h₀,?_⟩,by rwa [h₁],⟨rfl,?_⟩,he₂⟩,fun hne => ?_⟩
  · simpa only [ite_eq_left heq,one_smul] using hu
  · simpa only [ite_eq_left heq,one_smul] using hv
  · rw [hfu hne] at he₁
    rw [hfv hne] at he₂
    exact (dist_triangle p q z).trans_lt (by linarith)

theorem Pair.clear (h : Pair K w j H L A d R κ T ε F) :
    Full K w κ F ∧ Full K w κ (inverse F) := by
  refine ⟨fun i _ ht z hz => (h.run i ht hz).map (fun _ _ => trivial),?_⟩
  obtain ⟨hl,hl',ha,hr,hk,hkd,ht,he,hes,F,G,rfl,hF,hG⟩ := h
  rw [inverse_append]
  intro i t ht' z hz
  obtain ⟨q,_,hq,_⟩ := hG.backward.run hl' ha hr hk hkd zero_lt_one he i ht' hz
    (by linarith) (half_pos hk) (by linarith)
  obtain ⟨p,_,hp,_⟩ := hF.backward.run hl ha hr (half_pos hk) (by linarith)
    ht he i ht' (route_end hq).1.le le_rfl (half_pos hk) (by linarith)
  exact ⟨p,pair_route hq hp hk,trivial⟩

end SingleControl.PacketCut
