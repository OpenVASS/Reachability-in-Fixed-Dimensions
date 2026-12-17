import Statements.PackVisits
import Proofs.Upper.VisitDivision.Theorem

/-! Any interval still uses the original bound on blocks.
Packing independent intervals respects section boundaries. -/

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
variable {es gs : List (Visit d P)} {Ω : Finset (Letter d P)} {N Q : ℕ}

theorem LetterBlocks.sublist (h : LetterBlocks n cs) (hs : List.Sublist ds cs) :
    LetterBlocks n ds := by
  induction h generalizing ds with
  | nil =>
    obtain rfl := List.eq_nil_of_sublist_nil hs
    exact .nil
  | cons hh _ ih =>
    obtain ⟨us,vs,rfl,hu,hv⟩ := List.sublist_append_iff.mp hs
    exact .cons (fun _ h => hh _ (hu.subset h)) (ih hv)

theorem LetterBlocks.split (h : LetterBlocks n (cs++ds)) :
    LetterBlocks n cs ∧ LetterBlocks n ds :=
  ⟨h.sublist (List.sublist_append_left ..),h.sublist (List.sublist_append_right ..)⟩

namespace VisitPack

theorem refl (h : Visits G A a b cs) (hp : PoolsAt G A cs) :
    VisitPack G A a b cs cs :=
  ⟨h,hp,rfl,fun _ h => ⟨_,h,rfl⟩,fun _ h => ⟨_,h,rfl⟩,fun _ h => ⟨_,h,rfl⟩⟩

theorem append (h : VisitPack G A a i cs ds) (h' : VisitPack G A i b us vs) :
    VisitPack G A a b (cs++us) (ds++vs) := by
  refine ⟨h.visits.append h'.visits,h.pools.append h'.pools,?_,?_,?_,?_⟩
  · rw [moves_append,moves_append,h.word,h'.word]
  · intro p hp
    rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append ds vs) with he|⟨q,rfl⟩
    · obtain ⟨p',hp',he⟩ := h.cuts p he
      exact ⟨_,List.prefix_append_of_prefix hp',he⟩
    obtain ⟨q',hq',he⟩ := h'.cuts q ((List.prefix_append_right_inj ds).mp hp)
    exact ⟨cs++q',(List.prefix_append_right_inj cs).mpr hq',
      by rw [moves_append,moves_append,h.word,he]⟩
  · intro E hE
    rcases List.mem_append.mp hE with he|he
    · obtain ⟨F,hF,he⟩ := h.old E he
      exact ⟨F,List.mem_append_left _ hF,he⟩
    obtain ⟨F,hF,he⟩ := h'.old E he
    exact ⟨F,List.mem_append_right _ hF,he⟩
  intro E hE
  rcases List.mem_append.mp hE with he|he
  · obtain ⟨F,hF,he⟩ := h.cover E he
    exact ⟨F,List.mem_append_left _ hF,he⟩
  obtain ⟨F,hF,he⟩ := h'.cover E he
  exact ⟨F,List.mem_append_right _ hF,he⟩

theorem subcones (h : VisitPack G A a b cs ds) {J : Letter d Q}
    (hc : Subcones J cs) : Subcones J ds := by
  intro E he
  obtain ⟨F,hF,hh⟩ := h.old E he
  rw [← hh]
  exact hc F hF

theorem uses (h : VisitPack G A a b cs ds) (hu : Greedy.Uses Visit.letter Ω cs) :
    Greedy.Uses Visit.letter Ω ds := by
  intro E he
  obtain ⟨F,hF,hh⟩ := h.old E he
  exact hh ▸ hu F hF

theorem full (h : VisitPack G A a b cs ds) (hf : Greedy.Full Visit.letter Ω cs) :
    Greedy.Full Visit.letter Ω ds := by
  intro l hl
  obtain ⟨F,hF,rfl⟩ := hf l hl
  exact h.cover _ hF

theorem ceiling (h : VisitPack G A a b cs ds) (hc : Ceiling R x cs α) :
    Ceiling R x ds α := by
  intro us hu i hi
  obtain ⟨vs,hv,he⟩ := h.cuts us hu
  rw [he]
  exact hc _ hv i hi

end VisitPack

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
