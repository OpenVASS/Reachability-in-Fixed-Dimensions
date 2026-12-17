import Proofs.Upper.VisitDivision.Crossings

/-! Realize the variation pieces inside a single filled visit.
All retain the old letter and all their allowances fit the
original one. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection

variable {d P L M a b c e h i j k l n r X M' h' n' : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D : Finset (Fin d)}
    {x y z : Stock d} {p q m t : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}

namespace Plain

variable {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
variable {u v w : List (Stock d)} {s : Stock d} {us vs : List (Visit d P)} {I : Letter d P}

theorem Division.visits (h : Division T α p n)
    (hf : F.Valid G A) (hp : PoolAt G A F) (ha : F.first ≤ a)
    (hh : AtCuts G A a (F.last+1) p) (hb : Budget F.letter F.moves p) :
    ∃ cs, Visits G A a (F.last+1) cs ∧ PoolsAt G A cs ∧ moves cs = p ∧ cs.length = n ∧
      ∀ E ∈ cs, E.letter = F.letter ∧ ShortPiece T α E.moves ∧ E.moves ≠ [] ∧
        Budget F.letter F.moves E.moves := by
  induction h generalizing a with
  | nil =>
    cases hh
    exact ⟨[],.nil _,.nil,rfl,rfl,by simp⟩
  | @cons u v n hn hs _ ih =>
    obtain ⟨E,hE,hpo,_,hl,he,hm,hq⟩ := cut_divide G A F u v hf hp ha le_rfl hh hn
    have h₀ : F.first ≤ E.last := ha.trans (he ▸ hE.order)
    have hu : F.letter.admits u.sum := by rw [← hl,← hm];exact hE.admits
    have hv := at_letter hf (hq.offered (h₀.trans (Nat.le_succ _)) le_rfl hf.order)
      le_rfl le_rfl
    obtain ⟨cs,hcs,hpool,hmv,hk,hh'⟩ := ih (h₀.trans (Nat.le_succ _)) hq
      (hb.trans (omit_left hu))
    rw [← he]
    refine ⟨E::cs,.cons hE hcs,.cons hpo hpool,?_,by simp [hk],?_⟩
    · rw [moves_cons,hm,hmv]
    intro Y hY
    rcases List.mem_cons.mp hY with rfl|hY
    · exact ⟨hl,by rwa [hm],by rwa [hm],by rw [hm];exact hb.trans (omit_right hv)⟩
    exact hh' _ hY

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
