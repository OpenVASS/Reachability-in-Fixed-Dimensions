import Statements.TimedSites
import Proofs.Upper.LineStock.All

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping Linear.Selection

variable {d n k L V h s U B E : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J D W : Finset (Fin d)} {H : Space d} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {m : Fin n → Stock d}

namespace Timed

variable {f : Fin n → List (Site d)}

def gather (f : Fin n → List (Site d)) := (List.ofFn f).flatten

theorem len (f : Fin n → List (Site d)) :
    (gather f).length = ∑ k, (f k).length := by
  rw [gather,List.length_flatten,List.map_ofFn,List.sum_ofFn]
  rfl

theorem cons (f : Fin (n+1) → List (Site d)) :
    gather f = f 0 ++ gather (fun k : Fin n => f k.succ) := by
  rw [gather,List.ofFn_succ,List.flatten_cons];rfl

theorem bill_add (u v : List (Site d)) : billSum (u++v) = billSum u + billSum v := by
  simp [billSum]

theorem total (f : Fin n → List (Site d)) : billSum (gather f) = ∑ k, billSum (f k) := by
  induction n with
  | zero => simp [gather,billSum]
  | succ n ih =>
    rw [cons,bill_add,Fin.sum_univ_succ,ih]

theorem advance (m : Fin (n+1) → Stock d) (k : ℕ) :
    beforeSum m (k+1) = m 0 + beforeSum (fun j : Fin n => m j.succ) k := by
  simp [beforeSum,Fin.sum_univ_succ]

theorem boundary (hf : ∀ i, (f i).length ≤ 1) (hm : ∀ i, billSum (f i) = m i)
    (ht : gather f = us ++ vs) : ∃ k, billSum us = beforeSum m k := by
  induction n generalizing us with
  | zero =>
    simp [gather] at ht
    exact ⟨0,by simp [ht.1,billSum]⟩
  | succ n ih =>
    cases us with
    | nil => exact ⟨0,by simp [billSum]⟩
    | cons y ys =>
      rw [cons] at ht
      have hi {us : List (Site d)} := ih (us := us) (f := fun j => f j.succ) (m := fun j => m j.succ)
        (fun j => hf _) (fun j => hm _)
      have h₀ := hm 0
      have h₁ := hf 0
      cases he : f 0 with
      | nil =>
        rw [he,List.nil_append] at ht
        obtain ⟨k,hk⟩ := hi ht
        refine ⟨k+1,?_⟩
        rw [advance,← h₀,he]
        simpa [billSum] using hk
      | cons a as =>
        have h₂ : as = [] := by simpa [he] using h₁
        rw [h₂] at he
        rw [he,List.singleton_append,List.cons_append] at ht
        obtain ⟨rfl,h⟩ := List.cons.inj ht
        obtain ⟨k,hk⟩ := hi h
        refine ⟨k+1,?_⟩
        rw [advance,← h₀,he,← hk]
        simp [billSum]

end Timed
end VASS.Ordinary.Raw.Terminal
