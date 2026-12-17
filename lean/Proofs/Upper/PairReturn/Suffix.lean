import Proofs.Upper.PairReturn.Word
import Proofs.Upper.PaidVisits.Reserve

/-! After the selected visits, pay all their residuals on one
complete suffix. The variation guarantee includes the omitted tests
and every physical coordinate outside the test set. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P K L a b i j h M N n : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {I : Letter d P} {D R : Finset (Fin d)} {x y c : Stock d}
  {m p q u v r s t : List (Stock d)} {α β δ ε : ℝ}
  {cs ds us vs : List (Visit d P)} {Ω : Finset (Letter d P)}

theorem settle_prefix
    {w : List (Site d)} {es : List (Visit d P)}
    (hM : 0 < M) (hcap : P + visitCap d P P ≤ M)
    (hw : AtPeaks G A M h a C.first w) (hn : w.length ≤ us.length*M)
    (hm : w.map Site.move = moves es)
    (he : Changes ∅ us es r) (hq : Ledger.Paid D (x+c) (moves es))
    (hz : ∀ l ∈ D, 0 ≤ c l) (hr : ∀ l ∈ D, expense r l + r.sum l ≤ 2*c l)
    (hv : Visits G A C.first b (C::vs))
    (hu : Greedy.Uses Visit.letter Ω us) (hf : Greedy.Full Visit.letter Ω (C::vs))
    (ht : AllRaised G A h C.last)
    (hp : Ledger.Paid D (x+(moves us).sum) (moves (C::vs))) :
    Alphabet.Cover G A D (x+c) a b M h (us++C::vs) := by
  obtain ⟨u,h₁,h₂,h₃⟩ := he.pay hu hf hv hp hz (fun i hi => hr i (Finset.mem_sdiff.mp hi).1)
  obtain ⟨t,hy,hy'⟩ := visit_pools G A h b C vs hv ht u h₁
  have hy'' : t.length ≤ (C::vs).length*M := by
    rw [← List.length_map (f:=Site.move),hy',← (List.Forall₂.length_eq h₁)]
    exact Nat.le_mul_of_pos_right _ hM
  intro i j hi hj _
  refine ⟨w++t,((hw.append (hy.relax hcap le_rfl)).sub hi (by omega)),?_,?_⟩
  · rw [List.length_append,List.length_append,Nat.add_mul]
    exact Nat.add_le_add hn hy''
  rw [List.map_append,hm,hy',moves_append]
  exact ⟨he.transfer h₃,hq.append (by rw [add_right_comm]; exact h₂)⟩

end VASS.Ordinary.Raw.Terminal.Redemption
