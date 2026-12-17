import Statements.PrivateSites
import Proofs.Upper.PrivatePeaks.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}

namespace Private

theorem code_size (d L B : ℕ) :
    Fintype.card (Fin (L+1) × (Fin d → Fin (B+2))) = privateCount d L B := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  rfl

noncomputable def tag (hl : G.length ≤ L) (B : ℕ) (F : Finset (Fin d)) (x : Config d) :
    Fin (privateCount d L B) :=
  (Fintype.equivFinOfCardEq (code_size d L B))
    (⟨(G.map Arc.src).idxOf x.pc, Nat.lt_succ_of_le
       (List.idxOf_le_length.trans (by simpa using hl))⟩,
      fun i => ⟨if i ∈ F then min B (x.stock i) else B+1,by split <;> omega⟩)

theorem here (hx : Run G x u z) : x.pc ∈ G.map Arc.src ++ [z.pc] := by
  have := List.map_subset Arc.src hx.walk.subset
  rcases List.mem_append.mp hx.walk.start with h|h
  · exact List.mem_append_left _ (this h)
  exact List.mem_append_right _ h

theorem shared_pc {t : List ℕ} (hx : x.pc ∈ t ++ [z.pc]) (hy : y.pc ∈ t ++ [z.pc])
    (he : t.idxOf x.pc = t.idxOf y.pc) : x.pc = y.pc := by
  by_cases h : x.pc ∈ t
  · exact (List.idxOf_inj h).mp he
  by_cases h' : y.pc ∈ t
  · exact (List.idxOf_inj h').mp he.symm |>.symm
  simp [h] at hx
  simp [h'] at hy
  exact hx.trans hy.symm

theorem decode (hl : G.length ≤ L) (hx : Run G x u z) (hy : Run G y v z)
    (he : tag hl B F x = tag hl B W y) (hb : ∀ i ∈ F, x.stock i ≤ B)
    (hc : ∀ i ∈ W, y.stock i ≤ B) :
    F = W ∧ (MultiStore.lift B x (units W)).pc = (MultiStore.lift B y (units W)).pc := by
  have e := (Fintype.equivFinOfCardEq (code_size d L B)).injective he
  have hp := shared_pc (here hx) (here hy) (congrArg Fin.val (congrArg Prod.fst e))
  have hf (i) : (if i ∈ F then min B (x.stock i) else B+1) =
      (if i ∈ W then min B (y.stock i) else B+1) :=
    congrArg Fin.val (congrFun (congrArg Prod.snd e) i)
  have hfw : F = W := by
    ext i
    specialize hf i
    split_ifs at hf <;> first | omega | tauto
  subst F
  refine ⟨rfl,lift_pc hp ?_⟩
  intro f h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have hi' := Finset.mem_toList.mp hi
  have he' := hf i
  rw [if_pos hi',if_pos hi',min_eq_right (hb i hi'),min_eq_right (hc i hi')] at he'
  rw [Eliminate.read_unit,Eliminate.read_unit,he']

end Private
end VASS.Ordinary.Raw.Terminal
