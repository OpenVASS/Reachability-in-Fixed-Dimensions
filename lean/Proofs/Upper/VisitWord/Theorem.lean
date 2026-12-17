import Proofs.Upper.VisitWord.Ranges

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {J : Journey d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}
variable {n j : ℕ} {m₀ m₁ m₂ m₃ : List (Stock d)} {α₀ v₀ v₁ : Stock d}

variable {C D' : Visit d L} {cs ds us vs : List (Visit d L)}
    {js : List (Journey d)} {bs : List (Arc d)}

namespace Visits

theorem pools (h : Visits G A a b cs) (ht : ∀ C ∈ cs, AllRaised G A T C.last)
    (hm : List.Forall₂ (fun C v => C.letter.admits v) cs m₀) (hp : p ≤ a) (hb : p ≤ b-1) :
    ∃ t, AtPeaks G A (L + visitCap d L L) T p (b-1) t ∧ t.map Site.move = m₀ := by
  induction h generalizing p m₀ with
  | nil => cases hm; exact ⟨[],.nil hb,rfl⟩
  | @cons C b cs hc h ih =>
    cases hm with
    | cons hv hm =>
      have he : C.last ≤ b-1 := Nat.le_sub_one_of_lt h.le
      obtain ⟨Y,hy,rfl⟩ := hc.pool T (ht _ List.mem_cons_self) _ hv
      obtain ⟨t,ht',rfl⟩ := ih (fun D hD => ht D (List.mem_cons_of_mem _ hD)) hm
        (Nat.le_succ _) he
      exact ⟨Y::t,.cons (hp.trans hc.order) he hy ht',rfl⟩

theorem later (h : Visits G A a b (C::cs)) (ht : AllRaised G A T C.last) :
    ∀ D ∈ C::cs, AllRaised G A T D.last := by
  cases h with
  | cons _ ht' =>
    intro D hD
    rcases List.mem_cons.mp hD with rfl|hD
    · exact ht
    obtain ⟨h₁,_,hv⟩ := ht'.mem hD
    exact ht.later ((Nat.le_of_lt h₁).trans hv.order)

end Visits

theorem visit_pools : VisitPools := by
  intro d L G A T b C cs h ht m hm
  obtain ⟨_,hb,hc⟩ := h.mem (C := C) List.mem_cons_self
  exact h.pools (h.later ht) hm le_rfl (hc.order.trans (Nat.le_sub_one_of_lt hb))

end VASS.Ordinary.Raw.Terminal
