import Proofs.Upper.WholeDeletion.Fill

namespace VASS.Ordinary.Travel.Pricing.Shorten.Packing

variable {d k l L B C H M : ℕ} {I J K : Type} [DecidableEq K]
  {Q : K → Query d J} {A : K → I → Arc d → ℤ}
  {e y : K → Holding d} {w : List (Arc d)}

variable {u v : List (Var d K J)} {s : K × J} {a c : K}
  {n f p : Inventory d K (Var d K J)}
variable [Fintype K]

def small (u : List (Var d K J)) (B : ℕ) :=
  ∀ a w, .inl (a,w) ∈ u → w ≠ [] ∧ w.length ≤ B

theorem group_length (h : small u B) :
    (∑ a, (groups a u).flatten.length) ≤ B*u.length := by
  induction u with
  | nil => simp
  | cons x u ih =>
    have ht := ih (fun _ _ he => h _ _ (List.mem_cons_of_mem _ he))
    rw [List.length_cons,Nat.mul_succ]
    rcases x with ⟨c,w⟩|s
    · have eq (a : K) : (groups a (.inl (c,w)::u)).flatten.length =
          (groups a u).flatten.length + if c = a then w.length else 0 := by
        by_cases he : c = a <;> simp [he,add_comm]
      simp only [eq,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      exact Nat.add_le_add ht (h c w List.mem_cons_self).2
    · simp only [groups_right]
      exact ht.trans (Nat.le_add_right _ _)

theorem length_le (h : small n.extra B) :
    lengthSum (unpack n) ≤ (B+1)*n.amount := by
  have ht := group_length h
  rw [lengthSum]
  simp only [unpack,List.length_append,Finset.sum_add_distrib,Inventory.amount]
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    (ht.trans (Nat.mul_le_mul_right _ (Nat.le_succ B)))

theorem empty_unpack (h : lengthSum (unpack n) = 0) (a : K) :
    n.word a = [] ∧ (groups a n.extra).flatten = [] := by
  have he := Finset.single_le_sum (f:=fun a => (unpack n a).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  exact List.append_eq_nil_iff.mp (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (he.trans h.le)))

theorem length_positive [DecidableEq J] (h : small n.extra B) (hn : 1 ≤ n.amount)
    (hs : lengthSum (unpack n) = 0 → ∀ s, slack s n.extra = 0) :
    1 ≤ lengthSum (unpack n) := by
  apply Nat.pos_of_ne_zero
  intro he
  have hw (a) := empty_unpack he a
  have hem : n.extra = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro (⟨a,w⟩|s) ha
    · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil w (h _ _ ha).1
      have hx' : x ∈ (groups a n.extra).flatten :=
        List.mem_flatten.mpr ⟨w,mem_groups.mpr ha,hx⟩
      rw [(hw a).2] at hx'
      exact List.not_mem_nil hx'
    · exact (slack_pos ha).ne' (hs he s)
  simp [Inventory.amount,hem,fun a => (hw a).1] at hn

end VASS.Ordinary.Travel.Pricing.Shorten.Packing
