import Proofs.Upper.ReadingWidth.Labels
import Proofs.Upper.ReadingWidth.Product

/-! At each old control where cancellation is possible, a bound on
the spread of the actual readings suffices to bound the new alphabet. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {β : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}
variable {i : Fin d} {ξ η : Stocking d} {u v : List (Arc d)} {a' : Arc d}

theorem reading_bound_ge (d P B : ℕ) : P ≤ readingBound d P B := by
  have h : 0 < (B+1)^d := pow_pos (Nat.succ_pos _) _
  exact (Nat.le_mul_of_pos_right _ h).trans (Nat.le_mul_of_pos_right _ h)

theorem reading_alphabet : ReadingAlphabet := by
  intro d G A L P s h U hl ha hc
  obtain ⟨K,f,C,hk,hv,hs,hu,hr⟩ := rigid_chunk hl ha.1 hc (Finset.Subset.refl _)
  refine ⟨K,f,C,hk,hv,hs,hu,?_⟩
  intro B hn
  exact alphabet_of_size (fun a h i => (hv a h i).trans (reading_bound_ge ..))
    (fun _ hq _ hz => Seen.slot_bound hs hr hu.run (WidePair.bound hc hn) ha hq hz)

end VASS.Ordinary.Raw.Terminal.Outer
