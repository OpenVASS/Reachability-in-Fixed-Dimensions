import Statements.SelectionRank
import Proofs.Upper.SelectionRank.Induction

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping Budget

variable {d A B L M V N n m a b c p q r X : ℕ} {s : ℕ → Config d}
    {G w : List (Arc d)} {W : Finset (Fin d)} {x : Row d}

theorem Heights.Readings.travel (hs : Readings G W p q x w s)
    (h : ∀ a ≤ w.length, Linear.Bounded A (s a).stock) :
    Travel.Below W x w A := by
  intro u v he i hi
  have hb := h u.length (by rw [he,List.length_append];omega) i
  have ht := hs.exact u.length i hi
  rw [he,List.take_left] at ht
  rw [← ht]
  exact_mod_cast hb

theorem selection_rank : SelectionRank := by
  obtain ⟨c,h⟩ := Heights.all_ranks
  refine ⟨c+5,?_⟩
  intro d G W p q x w L V r X hl hv hr hd hL hV hM hx hw he ha hc
  obtain ⟨s,hs⟩ := Heights.readings hw he
  have ht := hs.stream hv hc
  have hi := hs.initial ha
  have hn := hs.number hl
  have hm := Heights.projected hl hv W
  constructor
  · intro hR
    have h₀ := h r hr (H := fun _ => (cycleSpace G).map (mask W)) (fun _ => hR)
      (fun _ => hm) ht hd hM hV (hn.trans hL) hx hi
    exact hs.travel fun a ha => (h₀ a ha).mono
      (iter_both (le_refl r) (Nat.le_add_right c 5) le_rfl)
  · intro hR
    exact hs.travel (Heights.stages hr (h r hr) (H := fun _ => (cycleSpace G).map (mask W))
      (fun _ => hR) (fun _ => hm) ht hd hM hV hx hi hn hL)

end VASS.Ordinary.Raw.Terminal
