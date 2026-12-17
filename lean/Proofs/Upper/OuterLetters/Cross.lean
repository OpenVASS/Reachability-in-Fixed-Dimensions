import Statements.OuterLetters
import Proofs.Upper.SelectionCrossing.Theorem
import Proofs.Upper.SelectionScan.Theorem

/-! A remaining responsive row or one crossing visit suffices for the full payment bound. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}

open Scales

theorem settled_part (h₀ : Settled G J C c r k L s h U) :
    Scales.Part G J C (selectionCost c r k (L+s+U)) (selectionCost c r k (L+s)) h := by
  obtain ⟨t,ht,hn,hp,hf⟩ := h₀
  exact ⟨t,ht,hn,hp,hf⟩

theorem part_settled (h₀ : Scales.Part G J C (selectionCost c r k (L+s+U))
    (selectionCost c r k (L+s)) h) : Settled G J C c r k L s h U := by
  obtain ⟨t,ht,hn,hp,hf⟩ := h₀
  exact ⟨t,ht,hn,hp,hf⟩

theorem covered : ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d)
    (J : Finset (Fin d)) (C : Chunk d) (r k L s h U : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
    C.Good G s h U → Responsive C.waiting H → 2 ≤ r → 1 ≤ k →
    rankOn H C.waiting ≤ r+1 →
    (C.after ≠ ∅ ∨ Crosses G H C r (s+L) h) → Settled G J C c r k L s h U := by
  obtain ⟨a,ha⟩ := selection_word
  obtain ⟨b,hb⟩ := selection_remainder
  refine ⟨a+1+b,?_⟩
  intro d G H J C r k L s h U hd hl hv hg hc hw hr hk hp he
  apply part_settled
  rcases he with he | he
  · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have := hw.rank (hc.progress.1 hi) hi
    obtain ⟨t,ht⟩ := hb G H C L s h U r hd hl hv hg hc hr (by omega)
    have ht' : Scales.Part G J C (selectionCost b r 1 (L+s+U)) (selectionCost b r 1 (L+s)) h :=
      ⟨t,licensed_stops _ _ _ _ _ _ _ hc (.inl ht.access),ht.count,
        fun i _ => ht.paid i (Finset.mem_univ _),ht.finish⟩
    have h₀ (n) : selectionCost b r 1 n ≤ selectionCost (a+1+b) r k n :=
      selectionCost.mono (by omega) le_rfl hk le_rfl
    exact ht'.relax (h₀ _) (h₀ _) le_rfl
  · obtain ⟨t,ht,hn,hm⟩ := ha G H C L s h U r _ _ hd hl hv hg hc hr le_rfl he
    have h₂ := (selectionCost.doubled (c := a) hr
      (by omega : L+s+(s+L) ≤ L+s+(L+s))).trans
      (selectionCost.mono (Nat.le_add_right _ b) le_rfl hk le_rfl)
    have h₃ := (selectionCost.doubled (c := a) hr
      (by omega : L+s+(s+L)+U ≤ L+s+U+(L+s+U))).trans
      (selectionCost.mono (Nat.le_add_right _ b) le_rfl hk le_rfl)
    obtain ⟨hp',hf⟩ := (hm.enlarge h₃).pay hc.run
    exact ⟨t,ht.relax h₂ le_rfl,hn.trans h₂,fun i _ => hp' i,hf⟩

end VASS.Ordinary.Raw.Terminal.Outer
