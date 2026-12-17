import Statements.WholeDeletion
import Proofs.Upper.Holding.Theorem
import Proofs.Upper.Shortening.Theorem

namespace VASS.Ordinary.Travel.Pricing.Shorten.Packing

variable {d k l L B C H M : ℕ} {I J K : Type} [DecidableEq K]
  {Q : K → Query d J} {A : K → I → Arc d → ℤ}
  {e y : K → Holding d} {w : List (Arc d)}

abbrev Var (d : ℕ) (K J : Type) := (K × List (Arc d)) ⊕ (K × J)

def get (a : K) : Var d K J → Option (List (Arc d))
  | .inl (c,w) => if c = a then some w else none
  | .inr _ => none

def groups (a : K) (u : List (Var d K J)) := u.filterMap (get a)

def unpack (n : Inventory d K (Var d K J)) (a : K) :=
  n.word a ++ (groups a n.extra).flatten

variable {u v : List (Var d K J)} {s : K × J} {a c : K}
  {n f p : Inventory d K (Var d K J)}

@[simp] theorem groups_nil (a : K) : groups (d:=d) (J:=J) a [] = [] := rfl

@[simp] theorem groups_append (a : K) (u v : List (Var d K J)) :
    groups a (u++v) = groups a u ++ groups a v := List.filterMap_append ..

@[simp] theorem groups_left (a c : K) (w : List (Arc d)) (u : List (Var d K J)) :
    groups a (.inl (c,w) :: u) = if c = a then w :: groups a u else groups a u := by
  by_cases h : c = a <;> simp [groups,get,h]

@[simp] theorem groups_right (a : K) (s : K × J) (u : List (Var d K J)) :
    groups a (.inr s :: u) = groups a u := rfl

theorem mem_groups : w ∈ groups a u ↔ Sum.inl (a,w) ∈ u := by
  induction u with
  | nil => simp
  | cons v u ih =>
    rcases v with ⟨c,z⟩|s
    · by_cases h : c = a
      · simp [h,ih]
      · simp [h,Ne.symm h,ih]
    · simp [ih]

theorem split_groups (h : n.splits p f) (a : K) :
    (groups a p.extra ++ groups a f.extra).Perm (groups a n.extra) := by
  rw [← groups_append]
  exact h.2.filterMap _

theorem split_unpack (h : n.splits p f) (a : K) :
    (unpack p a ++ unpack f a).Perm (unpack n a) := by
  have e := (split_groups h a).flatten
  rw [List.flatten_append] at e
  unfold unpack
  refine List.Perm.trans ?_ ((h.1 a).append e)
  simp only [List.append_assoc]
  exact (List.perm_append_comm_assoc ..).append_left _

end VASS.Ordinary.Travel.Pricing.Shorten.Packing
