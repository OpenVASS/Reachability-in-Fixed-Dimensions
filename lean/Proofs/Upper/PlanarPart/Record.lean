import Proofs.Upper.PlanarPart.Labels

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping Linear.Selection

variable {d n L E X T M U B l p r b c N K s h : ℕ} {G w u v : List (Arc d)}
    {W F D : Finset (Fin d)} {x y z : Config d} {A : Chunk d}
    {H : Space d} {t us vs : List (Site d)} {Y : Site d} {i : Fin d}
    {m : Fin n → Stock d} {a : Fin n → ℝ} {α : Stock d}

theorem AtCuts.beginEarlier (h : AtCuts G A M T p r t) (hl : l ≤ p) :
    AtCuts G A M T l r t := by
  cases h with
  | nil hp => exact .nil (hl.trans hp)
  | cons hp hk hy ht => exact .cons (hl.trans hp) hk hy ht

theorem AtCuts.le (h : AtCuts G A M T l r t) : l ≤ r := by
  cases h with
  | nil hu => exact hu
  | cons hu hv => exact hu.trans hv.le

theorem AtCuts.append (h : AtCuts G A M T l p us) (g : AtCuts G A M T p r vs) :
    AtCuts G A M T l r (us++vs) := by
  induction h with
  | nil he => exact g.beginEarlier he
  | cons he hk hy _ ih =>
    exact .cons he (hk.trans_le g.le) hy (ih g)

namespace StockPath

variable {m' : Fin A.word.length → Stock d} {a' : Fin A.word.length → ℝ}

def Recorded (G : List (Arc d)) (A : Chunk d) (M T : ℕ)
    (m : Fin A.word.length → Stock d) (a : Fin A.word.length → ℝ) (l r N : ℕ) :=
  ∃ t, AtCuts G A M T l r t ∧ t.length = N ∧
    billSum t = chord m a l r ∧ ∀ u v, t = u++v → ∃ q, billSum u = chord m a l q

namespace Recorded

theorem empty (h : l ≤ r) (he : pos m' a' r = pos m' a' l) :
    Recorded G A M T m' a' l r 0 := by
  refine ⟨[],.nil h,rfl,by simp [billSum,chord,he],?_⟩
  intro u v e
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e.symm
  exact ⟨l,by simp [billSum,chord]⟩

theorem single {k : Fin A.word.length} (hl : l ≤ k.val) (hr : k.val < r)
    (h : available G A M T k (chord m' a' l r)) :
    Recorded G A M T m' a' l r 1 := by
  obtain ⟨Y,hY,he⟩ := h
  refine ⟨[Y],.cons hl hr hY (.nil hr),rfl,by simp [billSum,he],?_⟩
  intro u v e
  cases u with
  | nil => exact ⟨l,by simp [billSum,chord]⟩
  | cons X u =>
    obtain ⟨rfl,h'⟩ := List.cons.inj e
    obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp h'.symm
    exact ⟨r,by simp [billSum,he]⟩

theorem append (h : Recorded G A M T m' a' l p N) (g : Recorded G A M T m' a' p r K) :
    Recorded G A M T m' a' l r (N+K) := by
  obtain ⟨u,hu,h₁,h₂,h₃⟩ := h
  obtain ⟨v,hv,g₁,g₂,g₃⟩ := g
  refine ⟨_,hu.append hv,by rw [List.length_append,h₁,g₁],?_,?_⟩
  · rw [Timed.bill_add,h₂,g₂,chord,chord,chord]
    abel
  intro a b he
  rcases List.append_eq_append_iff.mp he with ⟨t,rfl,hv'⟩ | ⟨t,hu',_⟩
  · obtain ⟨q,hq⟩ := g₃ _ _ hv'
    refine ⟨q,?_⟩
    rw [Timed.bill_add,h₂,hq,chord,chord,chord]
    abel
  exact h₃ _ _ hu'

end Recorded
end StockPath
end VASS.Ordinary.Raw.Terminal
