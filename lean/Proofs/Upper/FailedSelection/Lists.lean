import Statements.FailedSelection
import Proofs.Upper.PrivateSites.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}
variable {n j : ℕ} {m₀ m₁ m₂ m₃ : List (Stock d)} {α₀ v₀ v₁ : Stock d}

namespace OfferedList

theorem sub (ho : OfferedList G A a b m₀) (ha : p ≤ a) (hb : b ≤ q) :
    OfferedList G A p q m₀ := by
  induction ho generalizing p with
  | nil h => exact .nil (ha.trans (h.trans hb))
  | cons h h' hv _ ih => exact .cons (ha.trans h) (h'.trans hb) hv (ih le_rfl hb)

theorem divide (ho : OfferedList G A a b m₀) (ha : a ≤ k) (hb : k < b) :
    ∃ u v, m₀ = u++v ∧ OfferedList G A a k u ∧ OfferedList G A (k+1) b v := by
  induction ho with
  | nil => exact ⟨[],[],rfl,.nil ha,.nil hb⟩
  | @cons l r j v m h h' hv ht ih =>
    by_cases hj : j ≤ k
    · obtain ⟨u,w,rfl,h₁,h₂⟩ := ih hj hb
      exact ⟨v::u,w,rfl,.cons h hj hv h₁,h₂⟩
    exact ⟨[],v::m,rfl,.nil ha,.cons (Nat.lt_of_not_ge hj) h' hv ht⟩

theorem mem (ho : OfferedList G A a b m₀) (he : v₀ ∈ m₀) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ OfferedAt G A k v₀ := by
  induction ho with
  | nil => contradiction
  | cons hl hr hv _ ih =>
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨_,hl,hr,hv⟩
    obtain ⟨k,hk,h⟩ := ih he
    exact ⟨k,hl.trans hk,h⟩

theorem aggregate (ho : OfferedList G A a b m₀) :
    Conic (fun v => ∃ k, a ≤ k ∧ k ≤ b ∧ OfferedAt G A k v) m₀.sum := by
  suffices ∀ t : List (Stock d), t ⊆ m₀ →
      Conic (fun v => ∃ k, a ≤ k ∧ k ≤ b ∧ OfferedAt G A k v) t.sum from
    this _ (List.Subset.refl _)
  intro t ht
  induction t with
  | nil => exact .zero _
  | cons v t ih =>
    obtain ⟨hv,ht⟩ := List.cons_subset.mp ht
    exact Conic.add (Conic.single (ho.mem hv)) (ih ht)

end OfferedList

namespace AtPeaks

theorem sub (h : AtPeaks G A M T a b t) (ha : p ≤ a) (hb : b ≤ q) :
    AtPeaks G A M T p q t := by
  induction h generalizing p with
  | nil h => exact .nil (ha.trans (h.trans hb))
  | cons h h' hv _ ih => exact .cons (ha.trans h) (h'.trans hb) hv (ih le_rfl hb)

theorem le (h : AtPeaks G A M T a b t) : a ≤ b := by
  cases h with
  | nil h => exact h
  | cons ha hb => exact ha.trans hb

theorem append (h : AtPeaks G A M T a b t) (h' : AtPeaks G A M T b c l) :
    AtPeaks G A M T a c (t++l) := by
  induction h with
  | nil ha => exact h'.sub ha le_rfl
  | cons ha hb hy _ ih => exact .cons ha (hb.trans h'.le) hy (ih h')

theorem relax (h : AtPeaks G A M T a b t) (hm : M ≤ N) (ht : S ≤ T) :
    AtPeaks G A N S a b t := by
  induction h with
  | nil ha => exact .nil ha
  | cons ha hb hy _ ih =>
    obtain ⟨h,hg,hw,hz,hh⟩ := hy
    exact .cons ha hb ⟨h.increase hm,hg,hw,hz,fun _ hi => (hh _ hi).lower ht⟩ ih

end AtPeaks
end VASS.Ordinary.Raw.Terminal
