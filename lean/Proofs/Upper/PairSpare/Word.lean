import Proofs.Upper.PairSpare.Choice
import Statements.SpareWord

/-! The proof chooses the retained tests on each visit without changing
the word of letters. A counterexample to the small charge or growth
conditions is located at an actual sublist of an original visit. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P K L a b i j h M N n t : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {I : Letter d P} {D R T : Finset (Fin d)} {x y c : Stock d}
  {m p q u v r s : List (Stock d)} {α β δ ε : ℝ}
  {cs ds us vs : List (Visit d P)} {Ω : Finset (Letter d P)}

theorem choose_word (ht : SpareWord H D t N x cs) (hα : 0 ≤ α) (hβ : α ≤ 1)
    (hd : rankOn H D ≤ 3) (hz : ∃ z ∈ H, Available D z) (hp : Ledger.Paid D x (moves cs)) :
    Alerts H D t L α x cs ∨
      ∃ c, PairWord H D L N x cs c ∧ Exposure D t (cs.length*N) α x (moves cs) c := by
  induction cs generalizing x with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact .inr ⟨0,.nil _,Exposure.empty hα⟩
  | cons C cs ih =>
    obtain ⟨n,hn,he⟩ := ht [] C cs rfl
    rw [moves_nil,List.sum_nil,add_zero] at he
    rw [moves_cons] at hp
    have hs : SpareWord H D t N (x+C.moves.sum) cs := by
      intro us V vs hv
      have hh := ht (C::us) V vs (by simp [hv])
      rwa [moves_cons,List.sum_append,← add_assoc] at hh
    rcases he.choose (I := C.letter) (L := L) hα hβ hd hz hp.first with
      ha | ⟨c,hc,hc'⟩
    · exact .inl ⟨[],C,cs,rfl,by simpa using ha⟩
    rcases ih hs hp.last with ⟨us,V,vs,hv,hh⟩ | ⟨b,hb,hb'⟩
    · exact .inl ⟨C::us,V,vs,by simp [hv],
        by simpa only [moves_cons,List.sum_append,← add_assoc] using hh⟩
    refine .inr ⟨c+b,.cons hn hc hb,?_⟩
    rw [moves_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (hc'.raise hn (fun _ hi => hp.start hi)).add hb'

end VASS.Ordinary.Raw.Terminal.Redemption
