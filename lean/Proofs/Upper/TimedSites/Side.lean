import Proofs.Upper.TimedSites.Reset

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping Linear.Selection

variable {d n k L V h s U B E : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J D W : Finset (Fin d)} {H : Space d} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {m : Fin n → Stock d}
  {cs : List (Chunk d)} {α : Stock d} {N : ℕ}

namespace MovementPlan

variable {Z : MovementPlan d} {m : List (MovementPlan d)} {X : ℕ}

theorem exit_cost (hs : Sweep G s h U W x w y cs) (he : m.map part = cs)
    (hc : ∀ Z ∈ m, Charges J E B Z) (i : Fin d) :
    |(x.stock i : ℝ) + billSum (m.flatMap sites) i - y.stock i| ≤ (↑(cs.length*E) : ℝ) := by
  induction hs generalizing m with
  | nil =>
    obtain rfl := List.map_eq_nil_iff.mp he
    simp [billSum]
  | cons _ _ ih =>
    cases m with
    | nil => contradiction
    | cons Z m =>
      obtain ⟨rfl,he'⟩ := List.cons.inj he
      have h₁ := abs_le.mp ((hc Z List.mem_cons_self).finish i)
      have h₂ := abs_le.mp (ih he' (fun _ hm => hc _ (List.mem_cons_of_mem _ hm)))
      rw [List.flatMap_cons,Timed.bill_add,Pi.add_apply,List.length_cons,Nat.succ_mul,
        Nat.cast_add,abs_le]
      constructor <;> linarith

theorem count (hc : ∀ Z ∈ m, Charges J E B Z) :
    (m.flatMap sites).length ≤ m.length * B := by
  induction m with
  | nil => simp
  | cons Z m ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun _ hm => hc _ (List.mem_cons_of_mem _ hm)))
      ((hc Z List.mem_cons_self).count)

theorem totals (hs : Sweep G s h U W x w y cs) (he : m.map part = cs)
    (hc : ∀ Z ∈ m, Charges J E B Z) :
    (m.flatMap sites).length ≤ d*B ∧ Tests J (d*(U+E)) (liftMark x.stock) m ∧
    ∀ i, |(x.stock i : ℝ) + billSum (m.flatMap sites) i - y.stock i| ≤ (↑(d*(U+E)) : ℝ) := by
  have hd := hs.length.trans (show W.card ≤ d by simpa using Finset.card_le_univ W)
  have hm : m.length ≤ d := by simpa [← he] using hd
  refine ⟨(count hc).trans (Nat.mul_le_mul_right _ hm),
    test hs he hc (X := 0) (by rw [zero_add];exact Nat.mul_le_mul_right _ hd)
      (by simp [liftMark]),fun i => (exit_cost hs he hc i).trans ?_⟩
  exact_mod_cast Nat.mul_le_mul hd (Nat.le_add_left E U)

theorem assemble (hs : Sweep G s h U W x w y cs) (he : m.map part = cs)
    (hc : ∀ Z ∈ m, Costs G J L E B Z) : SideStock G J x y cs L B (d*(U+E)) m := by
  obtain ⟨hn,ht,hf⟩ := totals hs he (fun _ h => (hc _ h).charges)
  refine ⟨he,fun Z hZ => Timed.dated (hc Z hZ),hn,?_,ht,hf⟩
  intro Y hY
  obtain ⟨Z,hZ,h⟩ := List.mem_flatMap.mp hY
  exact (Timed.dated (hc Z hZ)).sites _ h

end MovementPlan
end VASS.Ordinary.Raw.Terminal
