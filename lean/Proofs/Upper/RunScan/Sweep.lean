import Proofs.Upper.RunScan.Cut

namespace VASS.Ordinary.Raw.Terminal

open Travel

variable {d l a b n m h s p q L B M D H U : ℕ} {G w u v t : List (Arc d)}
  {x y z : Config d} {J V W : Finset (Fin d)} {R : ℕ → ℕ}


variable {A : Chunk d} {c : List (Chunk d)} {s' H' U' : ℕ}

theorem Chunk.Good.relax (h : A.Good G s H U) (hs : s ≤ s') (hh : H' ≤ H) (hu : U ≤ U') :
    A.Good G s' H' U' := by
  refine ⟨h.run,h.nonempty,h.progress,fun i hi => (h.entry i hi).trans hs,?_,
    fun i hi _ _ _ e g => (h.ceiling i hi _ _ _ e g).trans hu,
    fun i hi _ _ _ e g => (h.small i hi _ _ _ e g).trans hs⟩
  intro i hi
  obtain ⟨u,v,e,he⟩ := h.hits i hi
  exact ⟨u,v,e,(Int.ofNat_le.mpr hh).trans he⟩

namespace Sweep

theorem relax (h : Sweep G s H U W x w y c) (hs : s ≤ s') (hh : H' ≤ H) (hu : U ≤ U') :
    Sweep G s' H' U' W x w y c := by
  induction h with
  | nil => exact .nil _
  | cons ha _ ih => exact .cons (ha.relax hs hh hu) ih

theorem run (h : Sweep G s H U W x w y c) : Run G x w y := by
  induction h with
  | nil => exact .nil _
  | cons ha _ ih => exact ha.run.append ih

theorem length (h : Sweep G s H U W x w y c) : c.length ≤ W.card := by
  induction h with
  | nil => exact Nat.zero_le _
  | cons ha _ ih => exact Nat.lt_of_le_of_lt ih (Finset.card_lt_card ha.progress)

theorem last (h : Sweep G s H U W x w y c) : w = [] ∨ ∃ i ∈ W, Limited G x w i U := by
  induction h with
  | nil => exact .inl rfl
  | @cons A y w c ha hb ih =>
    right
    rcases ih with rfl|⟨i,hi,hg⟩
    · obtain ⟨i,hi⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt (Finset.card_lt_card ha.progress))
      rw [List.append_nil]
      exact ⟨i,hi,ha.ceiling _ hi⟩
    · have hj := ha.progress.1 hi
      exact ⟨i,hj,Chunk.join ha.run (ha.ceiling i hj) hg⟩

end Sweep
end VASS.Ordinary.Raw.Terminal
