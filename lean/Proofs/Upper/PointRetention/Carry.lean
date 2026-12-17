import Proofs.Upper.PointRetention.Offer

/-! Carry the surplus forward. Every new prefix has a matching
old prefix, including prefixes ending inside a visit. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

open Outer hiding price
open Outer.RankSelection

variable {X Y M' L' h' j' g₀ f₀ n' e' c' l' k' : ℕ} {μ ν : ℕ → ℕ}
    {Z' Z₁ Z₂ : Reservation d} {K₀ H₀ : Space d} {hZ : ℝ}
variable {f' g' w' t' : List (Stock d)} {ρ η : ℝ}

variable {E F' : Visit d P} {es : List (Visit d P)} {x₀ y₀ z₀ : Stock d}
    {i₀ : Fin d} {U₀ : ℕ}

namespace Dominates

theorem total (hm : Dominates T m u) (hi : i₀ ∈ T) : m.sum i₀ ≤ u.sum i₀ := by
  induction hm with
  | nil => exact le_rfl
  | cons h _ ih =>
    rw [List.sum_cons,List.sum_cons]
    exact add_le_add (h _ hi) ih

theorem take_left (hm : Dominates T m u) (hp : p <+: u) :
    ∃ q, q <+: m ∧ Dominates T q p := by
  obtain ⟨v,rfl⟩ := hp
  exact ⟨_,List.take_prefix _ _,List.forall₂_take_append _ _ _ hm⟩

theorem paid (hm : Dominates T m u) (hp : Ledger.Paid T x m) : Ledger.Paid T x u := by
  intro p he i hi
  obtain ⟨q,hq,h⟩ := hm.take_left he
  exact (hp q hq i hi).trans (add_le_add le_rfl (h.total hi))

theorem floor (hm : Dominates T m u) (hr : R ⊆ T) (hf : Ledger.Floor R x m β) :
    Ledger.Floor R x u β := by
  intro p he
  obtain ⟨q,hq,h⟩ := hm.take_left he
  exact (hf q hq).trans (mass_le (fun _ hi => add_le_add le_rfl (h.total (hr hi))))

theorem rankFloor (hm : Dominates T m u) (hf : RankFloor V T x m β) :
    RankFloor V T x u β :=
  fun R hr he => hm.floor hr (hf R hr he)

end Dominates

namespace Kept

theorem improves_word (h : List.Forall₂ (Kept T k) cs ds) :
    Dominates T (moves cs) (moves ds) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact List.rel_append h.improves ih

theorem physical_word (h : List.Forall₂ (Kept T k) cs ds) :
    travel Finset.univ (moves ds) ≤ k * travel T (moves cs) := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    rw [moves_cons,moves_cons,travel_append,travel_append,mul_add]
    exact add_le_add h.physical ih

theorem changes (h : List.Forall₂ (Kept T k) cs ds) :
    ∃ t, Changes T cs ds t := by
  induction h with
  | nil => exact ⟨[],.nil⟩
  | @cons C D cs ds h _ ih =>
    obtain ⟨t,ht⟩ := ih
    have he : replace C D.moves = D := by
      simp only [replace,h.first,h.last,h.letter]
    rw [← he]
    exact ⟨_,ht.cons h.budget (fun _ hi => sub_nonpos.mpr (h.improves.total hi))⟩

theorem subcones (h : List.Forall₂ (Kept T k) cs ds) {J : Letter d B}
    (hc : Subcones J cs) : Subcones J ds := by
  induction h with
  | nil => simp [Subcones]
  | @cons C D cs ds h _ ih =>
    intro F hf
    rcases List.mem_cons.mp hf with rfl|hf
    · rw [← h.letter]
      exact hc _ List.mem_cons_self
    exact ih (fun E he => hc E (List.mem_cons_of_mem _ he)) F hf

theorem budget_word (h : List.Forall₂ (Kept T k) cs ds) {J : Letter d B}
    (hc : Subcones J cs) : Budget J (moves cs) (moves ds) := by
  induction h with
  | nil => exact budget_iff.mpr le_rfl
  | cons h _ ih =>
    exact budget_pair ⟨hc _ List.mem_cons_self _ h.budget.1,h.budget.2⟩
      (ih (fun E he => hc E (List.mem_cons_of_mem _ he)))

theorem ready (h : List.Forall₂ (Kept T k) cs ds) (hc : Subcones Z.cone cs)
    (hz : Z.Ready G A V T x a b (moves cs) L) :
    Z.Ready G A V T x a b (moves ds) L := by
  simpa using hz.portion (Finset.Subset.refl T) rfl le_rfl le_rfl
    (by simp : x-x ∈ V) (budget_word h hc) zero_lt_one le_rfl
    (by simp : (1:ℝ) ≤ (↑(1:ℕ):ℝ) * 1) (by simp : (L+1)*1 ≤ L+1)

end Kept

end VASS.Ordinary.Raw.Terminal.Redemption
