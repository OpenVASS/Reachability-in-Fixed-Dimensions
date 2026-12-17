import Proofs.Upper.FreeSelection.Suffix

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {J : Journey d} {P : ℕ} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}
variable {n j : ℕ} {m₀ m₁ m₂ m₃ : List (Stock d)} {α₀ v₀ v₁ : Stock d}

variable {C D' : Visit d L} {cs ds us vs : List (Visit d L)}
    {js : List (Journey d)} {bs : List (Arc d)}
variable {R μ : ℕ → ℕ} {Ω Ω' : Finset (Letter d L)}

namespace Free

theorem select (hc : VisitTest G A L μ) (h : Visits G A a b cs)
    (hr : Monotone R) (hu : Greedy.Uses Visit.letter Ω cs)
    (hw : p + Scan.width d (Ω.card+n) ≤ q) :
    ∃ x y, WindowLeft d p q n x y ∧ Choice G A (μ (R x)) (R y) a b cs := by
  induction Ω using Finset.strongInductionOn generalizing cs a p with
  | _ Ω ih =>
    by_cases he : cs = []
    · subst cs
      cases h
      exact ⟨p,q,⟨le_rfl,le_rfl,(Nat.add_le_add_left
        (Scan.width_mono d (Nat.le_add_left ..)) _).trans hw⟩,Choice.nil⟩
    obtain ⟨D,hD⟩ := List.exists_mem_of_ne_nil _ he
    by_cases hf : Greedy.Full Visit.letter Ω cs
    · obtain ⟨us,C,vs,rfl,hf',Ω',hs,hu'⟩ := Greedy.shortest ⟨_,hu D hD⟩ hu hf
      have hlt := Finset.card_lt_card hs
      have hy := StockPath.bisect d p q (Ω'.card+n) ((Nat.add_le_add_left
        (Scan.width_mono d (by omega : Ω'.card+n+1 ≤ Ω.card+n)) _).trans hw)
      let y := p + Scan.width d (Ω'.card+n)
      have hpy : p ≤ y := Nat.le_add_right ..
      by_cases ht : AllRaised G A (R y) C.last
      · have hp : p + Scan.width d n ≤ y :=
          Nat.add_le_add_left (Scan.width_mono _ (Nat.le_add_left ..)) _
        exact ⟨p,y,⟨le_rfl,(Nat.le_add_right ..).trans hy,hp⟩,success hc h hu hf' ht _⟩
      obtain ⟨c,_,h₂⟩ := h.divide
      obtain ⟨x,z,⟨hx,hz,hw'⟩,ht'⟩ := ih Ω' hs h₂.bounds.2.2 hu' hy
      exact ⟨x,z,⟨hpy.trans hx,hz,hw'⟩,continue_after hc h ht (hr hx) ht'⟩
    obtain ⟨Ω',hs,hu'⟩ := hu.smaller hf
    exact ih Ω' hs h hu' ((Nat.add_le_add_left (Scan.width_mono d
      (Nat.add_le_add_right (Finset.card_lt_card hs).le _)) _).trans hw)

end Free
end VASS.Ordinary.Raw.Terminal
