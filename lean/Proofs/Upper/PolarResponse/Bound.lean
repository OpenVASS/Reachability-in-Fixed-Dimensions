import Proofs.Upper.PolarResponse.Prices
import Proofs.Upper.QuietPayment.Visits
import Proofs.Upper.SupplyStock.Cost

/-! A single elementary update on the old price and the new size.
The exponent for the number of height tests uses neither of them. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain

variable {d L M P n a b i j r k p q s h B N T : ℕ} {G K : List (Arc d)}
    {A C : Chunk d} {H : Space d} {S W D : Finset (Fin d)}
    {x y z : Stock d} {m : List (Stock d)} {R μ : ℕ → ℕ}
    {cs : List (Visit d P)} {t : List (Site d)}

open Budget Bounds

theorem product_piece_cost (c : ℕ) : ∃ f, ∀ d P B N X,
    d ≤ X → P ≤ X → B ≤ X → N ≤ X →
    pieces d (B+1) N (ratio c d P (B+1) N) * (4*d+2) ≤ elementary f X := by
  obtain ⟨g,hg⟩ := supply_cost c
  have h := elementary_start (id : ℕ → ℕ)
  have u := (((h.add h).add (h.add (.const 1))).add h).elementary g
  have v := ((Within.const 4).mul h).add (.const 2)
  obtain ⟨f,hf⟩ := u.mul v
  refine ⟨f,?_⟩
  intro d P B N X hd hp hb hn
  apply le_trans _ (hf X)
  refine Nat.mul_le_mul ?_ (by change 4*d+2 ≤ 4*X+2; omega)
  apply le_trans ((Nat.le_add_left ..).trans (hg d P (B+1) N))
  exact elementary_mono _ (by change d+P+(B+1)+N ≤ X+X+(X+1)+X; omega)

theorem simple_letters : ∃ g, ∀ d P L, d ≤ L → P ≤ L →
    Alphabet.testCost d 0 (Fintype.card (Letter d P)) ≤ elementary g L+1 := by
  obtain ⟨g,hg⟩ := alphabet_budget 0
  refine ⟨g,?_⟩
  intro d P L hd hp
  apply le_trans _ (hg d L P hd hp).2
  unfold Alphabet.testCost Alphabet.testBase
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _

end VASS.Ordinary.Raw.Terminal.Outer
