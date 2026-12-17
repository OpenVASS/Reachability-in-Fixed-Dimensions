import Statements.Playback
import Proofs.Upper.Conic.Pool

namespace VASS.Ordinary.Travel

open Linear Linear.Ordered Finset
variable {d n L V M E p K B U N D : ℕ} {G H w u r b : List (Arc d)}
    {S : Finset (Fin d)} {x : Row d} {P : Pool d n}

theorem Return.empty (G : List (Arc d)) (p : ℕ) (hx : ∀ i ∈ S, 0 ≤ x i) :
    Return G S S x p [] := by
  refine ⟨.nil _,?_,fun _ _ => by simp⟩
  intro u v h i hi
  obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp h.symm
  simpa using hx i hi

theorem Return.join (h : Return G S S x p u) (g : Return G S S x p w) :
    Return G S S x p (u ++ w) :=
  ⟨h.trace.append g.trace,h.legal.append (g.legal.increase fun i hi =>
    by simp only [Pi.add_apply,h.zero i hi,add_zero,le_refl]),h.zero.append g.zero⟩

theorem Return.iterate (h : Return G S S x p w) (n : ℕ) :
    Return G S S x p (copies w n) :=
  ⟨h.trace.copies n,h.legal.copies (fun i hi => (h.zero i hi).ge) n,h.zero.copies _⟩

namespace Pool

theorem round (h : P.Valid G S p x B V K U E) (hx : ∀ i ∈ S, 0 ≤ x i)
    (a : Fin n → ℕ) (s : Finset (Fin n)) :
    ∃ w, Return G S S (clipped x (V*U)) p w ∧ w.length ≤ (∑ i ∈ s, a i)*U ∧
      ∀ i, E*(effect w i - K*(∑ z ∈ s, (a z : ℤ)*P.column z i)).natAbs ≤
        (∑ z ∈ s, a z)*(K*V) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨[],Return.empty G p (fun i hi => le_min (hx i hi) (Int.natCast_nonneg _)),
      Nat.zero_le _,fun _ => by simp⟩
  | @insert z s hz ih =>
    obtain ⟨w,hw,hl,he⟩ := ih
    refine ⟨_,((h.returns z).iterate (a z)).join hw,?_,?_⟩
    · rw [List.length_append,copies_length,sum_insert hz,add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (h.length z)) hl
    · intro i
      let r := effect (P.trace z) i - K*P.column z i
      let b := ∑ j ∈ s, (a j : ℤ)*P.column j i
      have eq : (a z : ℤ)*effect (P.trace z) i + effect w i -
          K*((a z : ℤ)*P.column z i + b) = a z*r + (effect w i - K*b) := by
        unfold r;ring
      rw [effect_append,effect_copies,sum_insert hz,sum_insert hz,eq,add_mul]
      refine (Nat.mul_le_mul_left E (Int.natAbs_add_le ..)).trans ?_
      rw [mul_add,Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_left_comm E (a z)]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (h.error z i)) (he i)

end Pool
end VASS.Ordinary.Travel
