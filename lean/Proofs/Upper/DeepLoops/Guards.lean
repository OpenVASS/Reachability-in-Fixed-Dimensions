import Statements.DeepLoops
import Proofs.Upper.DeepLoops.Reverse

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : List (Arc d)}
variable {cs ds : List (List (Arc d))} {z₁ z₂ z₃ : Row d}
variable {bs : List (List (List (Arc d)))} {e : Arc d}

open Travel

namespace Schedule


variable {X : Row d}

/-- The first copy can use the entire allowance for this word.
All further copies can start at least as high as the first one. -/
theorem block (hs : c ⊆ G) (hv : BoundUpdates G L)
    (he : n = 1 ∨ 0 ≤ effect c i) (hx : ((c.length+k)*L : ℕ) ≤ X i) :
    Legal {i} X (copies c n) ∧ (k*L : ℕ) ≤ (X + effect (copies c n)) i := by
  rw [Nat.add_mul] at hx
  have hl : Legal {i} X c := by
    apply Legal.by_length hs hv
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    rw [Nat.mul_comm]
    omega
  rcases he with rfl|h
  · have := effect_bound hs i L (fun _ h => hv _ h i)
    simp only [copies_succ,copies_zero,List.append_nil,Pi.add_apply]
    exact ⟨hl,by omega⟩
  · refine ⟨hl.copies (by simpa using h) n,?_⟩
    rw [Pi.add_apply,effect_copies]
    have := mul_nonneg (Int.natCast_nonneg n) h
    omega

theorem legal_left (h : Schedule G f p a q w k) (hv : BoundUpdates G L)
    (hi : 0 ≤ f i) (hx : (k*L : ℕ) ≤ X i) : Legal {i} X w := by
  induction h generalizing X with
  | nil =>
    apply Legal.by_length (List.nil_subset G) hv
    simpa using hx
  | @edge e a q w k ha _ ih =>
    obtain ⟨hl,ht⟩ := block (Walk.single ha).subset hv (.inl rfl) (k := k) hx
    exact hl.append (ih ht)
  | @loop p a q w k c n hc he _ ih =>
    have hs : n = 1 ∨ 0 ≤ effect c i := he.imp_right (fun g => (g i).1 hi)
    have ht : ((c.length+k)*L : ℕ) ≤ X i :=
      (Int.ofNat_le.mpr (Nat.mul_le_mul_right L (by omega))).trans hx
    obtain ⟨hl,h'⟩ := block hc.subset hv hs ht
    exact hl.append (ih h')

theorem execute (h : Schedule G f x.pc a y.pc w k) (hv : BoundUpdates G L)
    (he : ∀ i, stocks y i = stocks x i + effect w i)
    (hx : Deep G (k*L) x) (hy : Deep G (k*L) y) (hf : Floors G x) :
    Run G x w y := by
  apply Line.run_of h.walk he
  intro u v e i _
  by_cases hh : Live G i
  · by_cases hi : 0 ≤ f i
    · exact h.legal_left (X := stocks x) hv hi (Int.ofNat_le.mpr (hx i hh)) u v e i
        (Finset.mem_singleton_self _)
    have ht := h.reverse.legal_left (X := stocks y) (i := i) (reverse_update hv)
      (by rw [Pi.neg_apply];omega) (Int.ofNat_le.mpr (hy i hh))
    exact Line.undo he ht u v e i (Finset.mem_singleton_self _)
  have hw := h.walk
  rw [e] at hw
  obtain ⟨_,hu,_⟩ := hw.cut
  exact hf i hh _ _ hu

end Schedule
end VASS.Ordinary.Raw.Plane
