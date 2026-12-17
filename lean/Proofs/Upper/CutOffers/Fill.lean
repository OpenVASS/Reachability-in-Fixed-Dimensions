import Statements.CutOffers
import Proofs.Upper.GapBands.Theorem

/-! Fill every cut of a visit in order. Each cut has a
unique configuration because the execution is fixed. -/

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

namespace AtCuts

theorem sum_at (hr : Run G A.start A.word A.finish)
    (hp : OfferedList G A a a p) : OfferedAt G A a p.sum := by
  rw [← List.take_append_drop a A.word] at hr
  obtain ⟨z,hz,_⟩ := hr.cut
  refine ⟨z,hz,hp.aggregate.trans ?_⟩
  rintro v ⟨k,hl,hh,y,hy,hv⟩
  obtain rfl := hl.antisymm hh
  obtain rfl := hz.unique hy
  exact hv

theorem fill (hr : Run G A.start A.word A.finish)
    (hp : OfferedList G A a b p) (hab : a ≤ b) :
    ∃ q, AtCuts G A a (b+1) q ∧ Coarsens p q := by
  induction hab using Nat.decreasingInduction generalizing p with
  | self => exact ⟨_,.cons (sum_at hr hp) (.nil _),.single _⟩
  | of_succ a ha ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := hp.divide le_rfl ha
    obtain ⟨q,hq,hc⟩ := ih hv
    exact ⟨_,.cons (sum_at hr hu) hq,.cons hc⟩

theorem length (h : AtCuts G A a b p) : a+p.length = b := by
  induction h with
  | nil => simp
  | cons _ _ ih => rw [List.length_cons];omega

theorem le (h : AtCuts G A a b p) : a ≤ b := (Nat.le_add_right ..).trans_eq h.length

theorem offered (h : AtCuts G A a b p) (hl : i ≤ a) (hr : b ≤ j+1) (hi : i ≤ j) :
    OfferedList G A i j p := by
  induction h generalizing i with
  | nil => exact .nil hi
  | @cons a b x p hx hp ih =>
    have ha : a ≤ j := Nat.le_of_succ_le_succ (hp.le.trans hr)
    exact .cons hl ha hx (ih (Nat.le_succ _) hr ha)

theorem divide (h : AtCuts G A a b (p++q)) :
    ∃ i, AtCuts G A a i p ∧ AtCuts G A i b q := by
  induction p generalizing a with
  | nil => exact ⟨a,.nil a,h⟩
  | cons v p ih =>
    cases h with
    | cons hv hp =>
      obtain ⟨i,hi,ht⟩ := ih hp
      exact ⟨i,.cons hv hi,ht⟩

theorem append (h : AtCuts G A a b p) (h' : AtCuts G A b i q) :
    AtCuts G A a i (p++q) := by
  induction h with
  | nil => exact h'
  | cons hv _ ih => exact .cons hv (ih h')

end AtCuts

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
