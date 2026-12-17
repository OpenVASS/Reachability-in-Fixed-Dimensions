import Proofs.Upper.LinearMargin.Counts
import Proofs.Upper.Literal.Potentials

namespace VASS.Ordinary.Raw.Interior

open Chain Reversible Rounding Linear

variable {d k b m q D M L N B R H U Z : ℕ} {J : Journey d} {G : List (Arc d)}
    {I : Type} [Fintype I] {C : I → List (Arc d)} {n r : I → ℕ}
    {p : Raw.Price d} {P : Sheet d} {x y : Stocking d}

def edgeCost (k : ℕ) := k*(k*(k*k))

def priceBound (k : ℕ) := k + 2*edgeCost k + 1

def feeRate (k : ℕ) := (low k + 1)*priceBound k

theorem rate_le (hq : 0 < q) :
    q * low k * k + 2 * edgeCost k ≤ q * feeRate k := by
  rw [feeRate,← mul_assoc,mul_add,mul_one,add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by unfold priceBound;omega))
    ((show 2*edgeCost k ≤ priceBound k by unfold priceBound; omega).trans
      (Nat.le_mul_of_pos_left _ hq))

theorem fee (s : Schedule J k b) (hd : d ≤ k)
    (hw : Run J.graph J.start J.word J.finish)
    {n : Fin s.count → ℕ} (hn : Balance s.cycles s.path J.start J.finish n)
    {f : Row d} (hf : ∀ j, (f j).natAbs ≤ k)
    (hg : ∀ i, 0 ≤ cost f (s.cycles i)) (hi : ∃ i, 0 < cost f (s.cycles i))
    (hc : Linear.read (fun i => cost f (s.cycles i)) n ≤ (q*low k*Z : ℕ))
    (hz : Z ≤ k) (hq : 0 < q) :
    ∃ p : Raw.Price d, p.Proper J.graph ∧ p.Small (priceBound k) ∧
      p.total J.start J.finish ≤ q * feeRate k := by
  have hpos : CycleNonnegative J.graph f := by
    intro c h
    obtain ⟨i,rfl⟩ := s.catalogue.covers c h
    exact hg i
  have ha (a : Arc d) (he : a ∈ J.graph) :=
    (pairing_bound hf (s.updates a he)).trans (Nat.mul_le_mul_right _ hd)
  obtain ⟨p,rfl,hp,hpot⟩ := Raw.Price.potentials J.graph f _ hpos ha
  obtain ⟨i,hi⟩ := hi
  have h₁ : J.graph.length * (k*(k*k)) ≤ edgeCost k :=
    Nat.mul_le_mul_right _ s.length
  refine ⟨p,⟨hp,s.cycles i,s.catalogue.simple i,hi⟩,⟨fun i => (hf i).trans ?_,?_⟩,?_⟩
  · unfold priceBound; omega
  · intro j
    have := hpot j
    unfold priceBound
    omega
  have he (j) : effect J.word j = effect s.path j + volume s.cycles n j := by
    have := hn j
    have := hw.effect_eq j
    omega
  rw [prices] at hc
  have heq : cost p.row J.word = cost p.row s.path + pairing p.row (volume s.cycles n) := by
    rw [cost,funext he,pairing_add]; rfl
  have h₂ : (cost p.row s.path).natAbs ≤ edgeCost k :=
    (cost_bound s.walk.subset ha).trans (Nat.mul_le_mul_right _ s.path_size)
  have h₃ := hpot J.start.pc
  have h₄ := hpot J.finish.pc
  have h₅ := Nat.mul_le_mul_left (q * low k) hz
  have h₆ := hw.cost_eq p.row
  apply le_trans _ (rate_le hq)
  unfold Raw.Price.total Raw.Price.level
  omega

end VASS.Ordinary.Raw.Interior
