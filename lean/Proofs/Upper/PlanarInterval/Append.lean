import Statements.PlanarInterval
import Proofs.Upper.PlanarPiece.Theorem

/-! Stack requests on nested subintervals. Only the first answer
has to be weakened. In particular the two endpoints in the old
run need not coincide, so a bridge may separate the intervals. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain

variable {d L M P n a b i j r k p q s h B N T z c f g X : ℕ} {G K : List (Arc d)}
    {A C : Chunk d} {H : Space d} {S W D : Finset (Fin d)}
    {x y : Stock d} {m : List (Stock d)} {R μ : ℕ → ℕ}
    {cs : List (Visit d P)} {t : List (Site d)}
    {l u v w : List (Arc d)} {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}
    {α β : Config d} {m₁ m₂ : List (Stock d)} {k₁ k₂ n₁ n₂ : ℕ} {ν : ℕ → ℕ}

namespace Selects

theorem relax (h : Selects G A S x a b m μ R k n)
    (hk : k ≤ k₁) (hm : ∀ v, μ v ≤ ν v) (hn : ∀ v, n * μ v ≤ n₁ * ν v) :
    Selects G A S x a b m ν R k₁ n₁ := by
  intro p q z hw
  obtain ⟨u,v,h',hs⟩ := h p q z
    ((Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right hk z)) _).trans hw)
  exact ⟨u,v,h',hs.relax (hm _) le_rfl (hn _)⟩

theorem restore (h : Selects G A D x a b m μ R k n) (he : Ledger.FreeOrder (S \ D) x m) :
    Selects G A S x a b m μ R k n := by
  intro p q z hw
  obtain ⟨u,v,h',hs⟩ := h p q z hw
  exact ⟨u,v,h',hs.restore he⟩

theorem nil (hab : a ≤ b) (hx : ∀ i ∈ S, 0 ≤ x i) :
    Selects G A S x a b [] μ R 0 0 := by
  intro p q z hw
  rw [Nat.zero_add] at hw
  exact ⟨p,q,⟨le_rfl,le_rfl,hw⟩,Service.nil hab hx⟩

theorem append (hM : Monotone μ) (hR : Monotone R)
    (h₁ : Selects G A S x a b m₁ μ R k₁ n₁)
    (h₂ : Selects G A S (x+m₁.sum) i j m₂ μ R k₂ n₂) (hb : b ≤ i) :
    Selects G A S x a j (m₁++m₂) μ R (k₁+k₂) (n₁+n₂) := by
  intro p q z hw
  rw [Nat.add_assoc] at hw
  obtain ⟨s,t,⟨hps,htq,hst⟩,hl⟩ := h₁ p q (k₂+z) hw
  obtain ⟨u,v,⟨hu,hv,h⟩,hr⟩ := h₂ s t z hst
  have he := hM (hR hu)
  refine ⟨u,v,⟨hps.trans hu,hv.trans htq,h⟩,?_⟩
  rw [Nat.add_mul]
  exact ((hl.mono le_rfl hb).relax he (hR hv) (Nat.mul_le_mul_left _ he)).append hr

end Selects

end VASS.Ordinary.Raw.Terminal.Outer
