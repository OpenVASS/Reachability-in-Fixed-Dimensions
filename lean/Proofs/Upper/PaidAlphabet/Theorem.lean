import Proofs.Upper.PaidAlphabet.Induction

/-! One initial test, the bounded set of ranges, and all continuations on smaller alphabets. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

variable {d L a b c k n K N M h i j p q z l t B e D r : ℕ} {G : List (Arc d)}
    {A : Chunk d} {T : Finset (Fin d)} {x : Stock d} {μ R : ℕ → ℕ}
    {C : Visit d L} {cs ds us vs : List (Visit d L)} {Ω Ω' : Finset (Letter d L)} {I : Entrances G A L}

theorem paid_alphabet : PaidAlphabet := by
  obtain ⟨c,hc⟩ := supply_stock
  refine ⟨c,?_⟩
  intro d L G A T I K n e μ R p q hk ht hK test hr B he Ω
  obtain ⟨hl,h⟩ := hc d L n K
  have rule : RangeRule G A L T n K (Easy T B) (ratio c d L n K) :=
    fun a b cs vs x => h G A T a b cs vs x hk ht hK
  exact letters (Q:=Easy T B) test hr he rule hl hK hk Ω

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
