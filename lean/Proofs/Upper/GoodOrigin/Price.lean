import Statements.WideHigher
import Proofs.Upper.KernelRoom.Price
import Proofs.Upper.RankDefect.Chunk

/-! A pointwise price before the two sides are combined. The tests
on the actual support do not depend on the prescribed level. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}

open Scales

theorem good_price (hh : GoodRequests) (b : ℕ) :
    ∃ c g, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (A : Chunk d) (n L r s h U : ℕ),
      3 ≤ r → d ≤ n → d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
      Supported J H → Responsive J H → elementary b (L+s) < h →
      GoodOrigin G H J A n L r (elementary b (L+s)) → A.Good G s h U → A.waiting ⊆ J →
      Priced G J A n L r s h U c g := by
  obtain ⟨a,g,ha⟩ := hh b
  obtain ⟨u,hu⟩ := reads_selection
  obtain ⟨v,hv⟩ := pick
  obtain ⟨f,hf⟩ := cross_at
  obtain ⟨l,hl⟩ := request_budget g
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨m,hm⟩ := StockPath.contactBound e
  obtain ⟨z,hz⟩ := (e.elementary l).add (e.elementary m)
  let c := a+u+v+f
  refine ⟨c,z,?_⟩
  intro d G H J A n L r s h U hr hd hd' hn hV hg hj hw hB ho hc hs
  let k := elementary z n + 1
  have hr' : 2 ≤ r := by omega
  have hk : 1 ≤ k := Nat.succ_pos _
  have he : elementary l n + elementary m n ≤ elementary z n := hz n
  have h₀ : StockPath.contactCost d ≤ k :=
    ((hm d).trans (elementary_mono _ hd)).trans (by unfold k; omega)
  obtain ⟨h₁,h₂,_⟩ := hl d n hd
  have h₃ : n+d+1 ≤ k := by unfold k; omega
  by_cases sel : Selectable H J G.length r k A
  · have hp : Priced G J A n L r s h U v z := by
      apply Priced.of_request h₀
      intro R p q hR h₁ h₂
      subst s h
      exact hv G H J A L U R p q r k hd' hn hV (fun _ _ h => hg (closed_space h)) hc hr'
        hk sel hR
    exact hp.relax (by unfold c; omega) le_rfl
  by_cases hit : Crosses G H A r (s+L) h
  · have hp := hf G H J A L s h U r k hd' hn hV hg hc hr' hk hit
    exact (Priced.endpoint (g := z) le_rfl hp).relax (by unfold c; omega) le_rfl
  by_cases small : ∃ K, Reads G A K ∧ (LocalProjection K A.waiting A.after r ∨
      (rankOn (cycleSpace K) A.waiting ≤ r+1 ∧ K.length+d+1 ≤ k))
  · obtain ⟨K,hK,hR⟩ := small
    obtain ⟨t,ht⟩ := hu G K A L s h U r k hd' hn hV hc hr' (by omega) hK hR
    have hp : Scales.Part G J A (selectionCost u r k (L+s+U)) (selectionCost u r k (L+s)) h :=
      ⟨t,licensed_stops _ _ _ _ _ _ _ hc (.inl ht.access),ht.count,
        fun i _ => ht.paid i (Finset.mem_univ _),ht.finish⟩
    exact (Priced.endpoint (g := z) le_rfl hp).relax (by unfold c; omega) le_rfl
  have hard : HardPiece G H J A n L r s h U := by
    refine ⟨hc,hs,fun h => sel (.inl (.inl h)),?_,?_,?_,hit⟩
    · exact lt_of_not_ge fun h => sel (.inl (.inr h))
    · intro K hK
      have h : ¬LocalProjection K A.waiting A.after r := fun e => small ⟨K,hK,.inl e⟩
      unfold LocalProjection at h
      push Not at h
      exact h
    intro K hK he
    by_contra! h
    exact small ⟨K,hK,.inr ⟨by omega,by omega⟩⟩
  exact (ha G H J A n L r s h U hr hd hd' hn hV hg hj hw hB ho hard).relax
    (by unfold c; omega) (by omega)

theorem Priced.request (hp : Priced G J A n L r (R p) (R q) U c g) (hR : Monotone R)
    (hk : elementary g n + 1 ≤ k) :
    Request d p q (requestWidth d g n) (fun x y =>
      Scales.Part G J A (selectionCost c r k (L+R p+U)) (Scales.budget c r k L R x) (R y)) := by
  intro i j z hi hj hq
  have ht := (Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right
    (show elementary g n + 1 ≤ requestWidth d g n by unfold requestWidth; omega) z)) i).trans hq
  obtain ⟨x,y,hxy,h⟩ := hp R i j z hR (hR hi) (hR hj) ht
  exact ⟨x,y,hxy,h.part.relax (selectionCost.mono le_rfl le_rfl hk le_rfl)
    (selectionCost.mono le_rfl le_rfl hk le_rfl) le_rfl⟩

end VASS.Ordinary.Raw.Terminal.Outer
