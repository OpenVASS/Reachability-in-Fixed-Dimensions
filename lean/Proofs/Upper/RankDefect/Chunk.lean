import Proofs.Upper.RankDefect.Budget
import Proofs.Upper.RankDefect.Subgraph

/-! An individual request is discharged by planar selection, the
componentwise store, a short support, or a crossing. The residual
request keeps all four failures. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a f g z : ℕ}

open Scales

theorem cross_at :
    ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (C : Chunk d) (L s h U r k : ℕ),
      d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H → C.Good G s h U →
      2 ≤ r → 1 ≤ k → Crosses G H C r (s+L) h →
      Scales.Part G J C (selectionCost c r k (L+s+U)) (selectionCost c r k (L+s)) h := by
  obtain ⟨a,ha⟩ := selection_word
  refine ⟨a+1,?_⟩
  intro d G H J C L s h U r k hd hl hv hg hc hr hk he
  obtain ⟨t,ht,hn,hm⟩ := ha G H C L s h U r _ _ hd hl hv hg hc hr le_rfl he
  have h₂ := (selectionCost.doubled (c := a) hr
    (by omega : L+s+(s+L) ≤ L+s+(L+s))).trans
    (selectionCost.mono le_rfl le_rfl hk le_rfl)
  have h₃ := (selectionCost.doubled (c := a) hr
    (by omega : L+s+(s+L)+U ≤ L+s+U+(L+s+U))).trans
    (selectionCost.mono le_rfl le_rfl hk le_rfl)
  obtain ⟨hp,hf⟩ := (hm.enlarge h₃).pay hc.run
  exact ⟨t,ht.relax h₂ le_rfl,hn.trans h₂,fun i _ => hp i,hf⟩

theorem piece_request (hh : RankRequests) (b : ℕ) :
    ∃ c g, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (C : Chunk d) (n L U r k : ℕ) (R : ℕ → ℕ) (p q : ℕ),
      3 ≤ r → d ≤ n → d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
      Supported J H → Responsive J H → Monotone R → elementary b (L+R p) < R q →
      Origin G H J C n L r (elementary b (L+R p)) →
      C.Good G (R p) (R q) U → C.waiting ⊆ J →
      n+d+1 ≤ k → elementary g n + 1 ≤ k →
      Request d p q (requestWidth d g n) (fun x y =>
        Scales.Part G J C (selectionCost c r k (L+R p+U)) (Scales.budget c r k L R x) (R y)) := by
  obtain ⟨a,g,ha⟩ := hh b
  obtain ⟨u,hu⟩ := reads_selection
  obtain ⟨v,hv⟩ := pick
  obtain ⟨f,hf⟩ := cross_at
  let c := a+u+v+f
  refine ⟨c,g,?_⟩
  intro d G H J C n L U r k R p q hr hd hd' hl hV hg hj hw hR ht ho hc hs hn hK
  have hr' : 2 ≤ r := by omega
  have hk : 1 ≤ k := by omega
  have hG : CoversClosed G H := fun _ _ h => hg (closed_space h)
  have grow {w m i : ℕ} (hw : w ≤ c) (hm : m ≤ k) :
      selectionCost w r m i ≤ selectionCost c r k i :=
    selectionCost.mono hw le_rfl hm le_rfl
  have h₀ : Shrinks (fun x y => Scales.Part G J C (selectionCost c r k (L+R p+U))
      (Scales.budget c r k L R x) (R y)) :=
    shrinks G J C _ (Scales.budget_mono c r k L hR) hR
  by_cases sel : Selectable H J G.length r k C
  · apply (hv G H J C L U R p q r k hd' hl hV hG hc hr' hk sel hR).map
      (show StockPath.contactCost d ≤ requestWidth d g n by unfold requestWidth;omega)
    intro i j h
    exact h.relax (grow (by unfold c;omega) le_rfl) (grow (by unfold c;omega) le_rfl) le_rfl
  by_cases hit : Crosses G H C r (R p+L) (R q)
  · have h := hf G H J C L _ _ U r k hd' hl hV hg hc hr' hk hit
    exact fixed (h.relax (grow (by unfold c;omega) le_rfl)
      (grow (by unfold c;omega) le_rfl) le_rfl) h₀
  by_cases small : ∃ K, Reads G C K ∧ (LocalProjection K C.waiting C.after r ∨
      (rankOn (cycleSpace K) C.waiting ≤ r+1 ∧ K.length+d+1 ≤ k))
  · obtain ⟨K,hread,hrank⟩ := small
    obtain ⟨t,ht'⟩ := hu G K C L _ _ U r k hd' hl hV hc hr' (by omega) hread hrank
    have h : Scales.Part G J C (selectionCost u r k (L+R p+U))
        (selectionCost u r k (L+R p)) (R q) :=
      ⟨t,licensed_stops _ _ _ _ _ _ _ hc (.inl ht'.access),ht'.count,
        fun i _ => ht'.paid i (Finset.mem_univ _),ht'.finish⟩
    exact fixed (h.relax (grow (by unfold c;omega) le_rfl)
      (grow (by unfold c;omega) le_rfl) le_rfl) h₀
  have hard : HardPiece G H J C n L r (R p) (R q) U := by
    refine ⟨hc,hs,fun h => sel (.inl (.inl h)),?_,?_,?_,hit⟩
    · exact lt_of_not_ge fun h => sel (.inl (.inr h))
    · intro K hK
      have h : ¬LocalProjection K C.waiting C.after r := fun e => small ⟨K,hK,.inl e⟩
      unfold LocalProjection at h
      push Not at h
      exact h
    intro K hK he
    by_contra! h
    exact small ⟨K,hK,.inr ⟨by omega,by omega⟩⟩
  intro i j z hi hj' hq
  have ht' := (Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right
    (show elementary g n + 1 ≤ requestWidth d g n by unfold requestWidth;omega) z)) i).trans hq
  obtain ⟨x,y,hxy,h⟩ := ha G H J C n L r _ _ U hr hd hd' hl hV hg hj hw ht ho hard
    R i j z hR (hR hi) (hR hj') ht'
  exact ⟨x,y,hxy,h.part.relax (grow (by unfold c;omega) hK)
    (grow (by unfold c;omega) hK) le_rfl⟩

end VASS.Ordinary.Raw.Terminal.Outer
