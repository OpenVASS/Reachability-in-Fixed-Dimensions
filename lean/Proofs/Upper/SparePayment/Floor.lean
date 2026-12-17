import Proofs.Upper.SparePayment.Cost
import Proofs.Upper.QuietPayment.Range

/-! The motion bound is for the entire chronological list. Regrouping it into different visits leaves both the bound and all cuts unchanged. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
    {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
    {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
    {m : List (Stock d)} {α : Stock d} {v : Stock d}

open Retain Redemption Linear.Ledger

variable {a b t' j D M X N : ℕ} {T : Finset (Fin d)}
    {cs ds us vs : List (Visit d P)} {V' : Visit d P} {x' : Stock d}

theorem travel_total {Y : ℝ} (h : ∀ V ∈ cs, travel T V.moves ≤ Y) :
    travel T (moves cs) ≤ cs.length * Y := by
  induction cs with
  | nil => simp
  | cons V vs ih =>
    rw [moves_cons,travel_append,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm (_ * _)]
    exact add_le_add (h _ List.mem_cons_self) (ih fun W hw => h W (List.mem_cons_of_mem _ hw))

theorem Quiet.control (h : Quiet T n X D x' cs) (hp : Ledger.Paid T x' (moves cs))
    (hk : 1 ≤ X) (hn : cs.length ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ Ledger.Floor T x' (moves cs) A ∧
      travel T (moves cs) ≤ travelFactor d n X D * A := by
  have hx := mass_nonneg (x := x') (T := T) (fun _ hi => hp.start hi)
  refine ⟨_,by positivity,h.1.floor hp hk hn,?_⟩
  apply (travel_total h.2).trans
  rw [travelFactor,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast Nat.ne_of_gt hk))]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)

theorem travel_infix {u v w : List (Stock d)} (T : Finset (Fin d)) :
    travel T v ≤ travel T (u++(v++w)) := by
  rw [travel_append,travel_append]
  exact (le_add_of_nonneg_right (travel_nonneg T w)).trans
    (le_add_of_nonneg_left (travel_nonneg T u))

end VASS.Ordinary.Raw.Terminal.Outer
