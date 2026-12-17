import Proofs.Upper.WholeDeletion.Variables

namespace VASS.Ordinary.Travel.Pricing.Shorten.Packing

variable {d k l L B C H M : ℕ} {I J K : Type} [DecidableEq K]
  {Q : K → Query d J} {A : K → I → Arc d → ℤ}
  {e y : K → Holding d} {w : List (Arc d)}

variable {u v : List (Var d K J)} {s : K × J} {a c : K}
  {n f p : Inventory d K (Var d K J)}

variable [DecidableEq J]

def forTest (s : K × J) (x : Var d K J) := decide (x = .inr s)

def slack (s : K × J) (u : List (Var d K J)) := u.countP (forTest s)

@[simp] theorem slack_nil (s : K × J) : slack (d:=d) s [] = 0 := rfl

@[simp] theorem slack_add (s : K × J) (u v : List (Var d K J)) :
    slack s (u++v) = slack s u + slack s v := List.countP_append

@[simp] theorem slack_left (s : K × J) (a : K) (w : List (Arc d)) (u : List (Var d K J)) :
    slack s (.inl (a,w)::u) = slack s u := by simp [slack,forTest]

theorem slack_pos (h : Sum.inr s ∈ u) : 0 < slack s u :=
  List.countP_pos_iff.mpr ⟨_,h,by simp [forTest]⟩

theorem fill_one (c : K) (v : List (List (Arc d))) :
    ∃ u : List (Var d K J), (∀ a, groups a u = if c = a then v else []) ∧
      ∀ z, slack z u = 0 := by
  induction v with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons w v ih =>
    obtain ⟨u,hu,he⟩ := ih
    refine ⟨.inl (c,w)::u,fun a => ?_,fun z => ?_⟩
    · by_cases h : c = a <;> simp [hu,h]
    · rw [slack_left,he]

theorem fill_groups (g : K → List (List (Arc d))) (s : Finset K) :
    ∃ u : List (Var d K J), (∀ a, groups a u = if a ∈ s then g a else []) ∧
      ∀ z, slack z u = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp⟩
  | @insert c s hc ih =>
    obtain ⟨v,hv,hv'⟩ := fill_one (J:=J) c (g c)
    obtain ⟨u,hu,hu'⟩ := ih
    refine ⟨v++u,fun a => ?_,by simp [hv',hu']⟩
    by_cases h : c = a
    · subst a; simp [hu,hv,hc]
    · simp [hu,hv,h,Ne.symm h]

theorem fill_slack (r : K × J → ℕ) (s : Finset (K × J)) :
    ∃ u : List (Var d K J), (∀ a, groups a u = []) ∧
      ∀ z, slack z u = if z ∈ s then r z else 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp⟩
  | @insert c s hc ih =>
    obtain ⟨u,hu,hu'⟩ := ih
    refine ⟨List.replicate (r c) (.inr c) ++ u,?_,fun z => ?_⟩
    · intro a
      rw [groups_append,hu,List.append_nil]
      exact List.filterMap_replicate_of_none (f := get a) rfl
    · rw [slack_add,hu',slack,List.countP_replicate]
      by_cases h : c = z
      · subst z; simp [forTest,hc]
      · simp [forTest,h,Ne.symm h]

theorem encode [Fintype K] [Fintype J] (g : K → List (List (Arc d))) (r : K × J → ℕ) :
    ∃ u : List (Var d K J), (∀ a, groups a u = g a) ∧ ∀ z, slack z u = r z := by
  obtain ⟨v,hv,hv'⟩ := fill_groups (J:=J) g Finset.univ
  obtain ⟨u,hu,hu'⟩ := fill_slack (d:=d) r Finset.univ
  exact ⟨v++u,by simp [hv,hu],by simp [hv',hu']⟩

end VASS.Ordinary.Travel.Pricing.Shorten.Packing
