import Proofs.Upper.Mixed.Moves

namespace VASS.Ordinary.Raw.Exchange

open Plane Store
variable {d p q r b t L M N T B Q K n m : ℕ} {G H W R w u v c : List (Arc d)}
    {x y z : Config d} {i j : Fin d} {a e : Arc d} {X Y Z : Row d}
    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

theorem Moves.align {a b : ℕ} (h : Moves G p i N M) (he : a % N = b % N) :
    ∃ c n, Walk G p c p ∧ c.length ≤ M ∧ (a : ℤ) + effect (copies c n) i = b := by
  have hd := Nat.mod_add_div a N
  have ht := Nat.mod_add_div b N
  rcases le_total (a/N) (b/N) with hl|hl
  · obtain ⟨c,hc,hm,he'⟩ := h.forward
    refine ⟨c,b/N-a/N,hc,hm,?_⟩
    rw [effect_copies,he']
    have hh : a+(b/N-a/N)*N = b := by
      nth_rw 1 [← hd]
      rw [he,add_assoc,mul_comm (b/N-a/N),← Nat.mul_add,Nat.add_sub_of_le hl,ht]
    exact_mod_cast hh
  · obtain ⟨c,hc,hm,he'⟩ := h.backward
    refine ⟨c,a/N-b/N,hc,hm,?_⟩
    rw [effect_copies,he',mul_neg,← sub_eq_add_neg,sub_eq_iff_eq_add]
    have hh : a = b+(a/N-b/N)*N := by
      nth_rw 1 [← ht]
      rw [← he,add_assoc,mul_comm (a/N-b/N),← Nat.mul_add,Nat.add_sub_of_le hl,hd]
    exact_mod_cast hh

theorem copies_range (hc : c ⊆ G) (hm : c.length ≤ M)
    (hv : BoundUpdates G L) (he : copies c n = u ++ v) (i : Fin d) :
    min 0 (effect (copies c n) i) - (M*L : ℕ) ≤ effect u i ∧
    effect u i ≤ max 0 (effect (copies c n) i) + (M*L : ℕ) := by
  induction n generalizing u with
  | zero =>
    obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp he.symm
    simp only [copies_zero,effect_nil];omega
  | succ n ih =>
    rw [copies_succ] at he ⊢
    rw [effect_append]
    rcases List.append_eq_append_iff.mp he with ⟨s,rfl,h⟩|⟨s,rfl,h⟩
    · have := ih h
      have hh : 0 ≤ effect c i ∧ 0 ≤ effect (copies c n) i ∨
          effect c i ≤ 0 ∧ effect (copies c n) i ≤ 0 := by
        rw [effect_copies]
        rcases le_total 0 (effect c i) with h|h
        · exact .inl ⟨h,mul_nonneg (Int.natCast_nonneg _) h⟩
        exact .inr ⟨h,mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) h⟩
      rw [effect_append]
      omega
    · have ht := (effect_bound (List.append_subset.mp hc).1 i L (fun _ h => hv _ h _)).trans
        (Nat.mul_le_mul_right _ ((Nat.le_add_right ..).trans (List.length_append ▸ hm)))
      omega

theorem lift_walk (h : Walk G p w q) (a : ℤ)
    (hb : ∀ s t, w = s ++ t → (a + effect s i).natAbs ≤ B) :
    ∃ u, Walk (box G i B) (pack B p a) u (pack B q (a + effect w i)) ∧
      u.map (project B) = w := by
  induction h generalizing a with
  | nil => exact ⟨[],by rw [effect_nil,add_zero];exact .nil _,rfl⟩
  | @cons e w q he _ ih =>
    have h₁ : a.natAbs ≤ B := by simpa using hb [] _ rfl
    have h₂ : (a+pairing (Eliminate.unit i) e.change).natAbs ≤ B := by
      simpa using hb [e] w rfl
    have h₃ : ∀ s t, w = s ++ t →
        (a+pairing (Eliminate.unit i) e.change + effect s i).natAbs ≤ B := by
      rintro s t rfl
      rw [Eliminate.pair_unit,add_assoc,← effect_cons]
      exact hb (e::s) _ rfl
    obtain ⟨u,hu,hu'⟩ := ih _ h₃
    rw [effect_cons,← add_assoc,← Eliminate.pair_unit i e.change]
    exact ⟨_,.cons (lift_mem he h₁ h₂) hu,by rw [List.map_cons,project_lift h₁ h₂,hu']⟩

end VASS.Ordinary.Raw.Exchange
