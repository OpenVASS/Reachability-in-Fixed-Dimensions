import Statements.RetainStock
import Proofs.Upper.FreeSelection.Choice
import Proofs.Upper.OmitTests.Mass

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}

@[simp] theorem moves_nil : moves ([] : List (Visit d P)) = [] := rfl

@[simp] theorem moves_cons (C : Visit d P) (cs : List (Visit d P)) :
    moves (C::cs) = C.moves ++ moves cs := rfl

@[simp] theorem moves_append (cs ds : List (Visit d P)) :
    moves (cs++ds) = moves cs ++ moves ds := List.flatMap_append

theorem shuffle (h : Preserves p (q++r)) (g : Preserves u (s++t)) :
    Preserves (p++u) ((q++s)++(r++t)) := by
  apply (h.append g).trans
  constructor
  · simp only [List.sum_append]
    ac_rfl
  · simp only [expense_append]
    exact le_of_eq (by ac_rfl)

theorem Budget.trans (h : Budget I p q) (g : Budget I q r) : Budget I p r := by
  have e : q.sum - r.sum + (p.sum-q.sum) = p.sum-r.sum := by abel
  refine ⟨e ▸ Conic.add g.1 h.1,h.2.trans ?_⟩
  apply (g.2.append (.refl _)).trans
  rw [List.append_assoc]
  have ht := Preserves.single [q.sum-r.sum,p.sum-q.sum]
  rw [List.sum_cons,List.sum_singleton,e] at ht
  exact (Preserves.refl r).append ht

def replace (C : Visit d P) (q : List (Stock d)) : Visit d P := { C with moves := q }

theorem valid_replace (hc : C.Valid G A) (ho : OfferedList G A C.first C.last q) :
    (replace C q).Valid G A :=
  ⟨hc.order,hc.end_le,ho,hc.include_moves,hc.pool⟩

theorem Changes.nil : Changes R ([] : List (Visit d P)) [] [] :=
  ⟨.nil,.nil,by simp,.refl _⟩

theorem Changes.cons (h : Changes R cs ds r) (hb : Budget C.letter C.moves q)
    (hn : ∀ i ∈ R, (C.moves.sum - q.sum) i ≤ 0) :
    Changes R (C::cs) (replace C q::ds) ((C.moves.sum-q.sum)::r) := by
  refine ⟨.cons ⟨rfl,rfl,rfl⟩ h.fixed,.cons hb.1 h.debts,?_,shuffle hb.2 h.account⟩
  intro v hv
  rcases List.mem_cons.mp hv with rfl|hv
  · exact hn
  exact h.signs _ hv

theorem Changes.length (h : Changes R cs ds r) : cs.length = ds.length := h.fixed.length_eq

theorem Changes.letters (h : Changes R cs ds r) : cs.map Visit.letter = ds.map Visit.letter := by
  have hh := h.fixed
  clear h
  induction hh with
  | nil => rfl
  | cons he _ ih => simp only [List.map_cons,he.2.2,ih]

theorem Changes.uses (h : Changes R cs ds r) (hu : Greedy.Uses Visit.letter Ω cs) :
    Greedy.Uses Visit.letter Ω ds := by
  intro D hd
  have hd' := List.mem_map_of_mem (f := Visit.letter) hd
  rw [← h.letters] at hd'
  obtain ⟨C,hc,he⟩ := List.mem_map.mp hd'
  rw [← he]
  exact hu _ hc

end Retain
end VASS.Ordinary.Raw.Terminal
