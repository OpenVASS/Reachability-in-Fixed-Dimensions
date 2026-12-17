import Proofs.Upper.Plateau.Front
import Proofs.Upper.Plateau.Turn

/-! A reverse advance leaves enough stock at the end of the central
word to pay for a small copy of the entire old expense. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

variable {M E : ℕ}

namespace Shelf

variable {G : ℕ} {ms : List X}


theorem expense_max {B : ℝ} (hi : i ∈ T) (hp : Paid T x p)
    (hb : ∀ u, u <+: p → x i + u.sum i ≤ B) : expense p i ≤ p.length * B := by
  induction p generalizing x with
  | nil => simp [expense]
  | cons v p ih =>
    have hx : x i ≤ B := by simpa using hb [] List.nil_prefix
    have hy : x i + v i ≤ B := by simpa using hb [v] (List.prefix_append [v] p)
    have ht : Paid T (x+v) p := by
      simpa using (Paid.last (p := [v]) (q := p) hp)
    have hle := ih ht (fun u hu => by
      have hw := hb (v::u) (List.cons_prefix_cons.mpr ⟨rfl,hu⟩)
      rwa [List.sum_cons,Pi.add_apply,← add_assoc] at hw)
    have h₁ := ht.start hi
    rw [Pi.add_apply] at h₁
    have hv : variation v i ≤ B := abs_le.mpr ⟨by linarith only [hx,h₁],
      by linarith only [hy,hp.start hi]⟩
    rw [expense_cons,Pi.add_apply,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm (_ * B)]
    exact add_le_add hv hle

theorem back (hf : Front d n M G) (hm : SmallColumns C M)
    (hn : cs.length ≤ n) (hu : Greedy.Uses f S cs)
    (hd : Greedy.Complete f S T.card es) (ha : Assigned f C cs p) (hp : Paid T x p) :
    ∃ q s, Assigned f C cs q ∧ Assigned f C es s ∧ Paid T x (q++s) ∧
      Preserves p (q++s) ∧ ∀ i ∈ T, expense p i ≤ (n:ℝ) * G * (x+q.sum) i := by
  obtain ⟨r,t,h,hg⟩ := hf f S (opposite C) T cs.reverse es.reverse (x+p.sum) (turn p)
    (small hm) (by simpa using hn) (fun _ hx => hu _ (List.mem_reverse.mp hx))
    (complete hd) (assigned ha) (paid hp)
  have he : x+p.sum+(r++t).sum = x := by rw [h.preserve.1,total,add_neg_cancel_right]
  have hq := paid (h.supply.append h.tail)
  rw [he,turn_append] at hq
  refine ⟨turn t,turn r,?_,?_,hq,?_,?_⟩
  · simpa using assigned h.late
  · simpa using assigned h.early
  · rw [← turn_append]
    exact ⟨by rw [total,h.preserve.1,total,neg_neg],
      by rw [cost,← cost p];exact h.preserve.2⟩
  · intro i hi
    have hsum : x+(turn t).sum = x+p.sum+r.sum := by
      rw [List.sum_append,← add_assoc] at he
      rw [total,← sub_eq_add_neg,sub_eq_iff_eq_add]
      exact he.symm
    have hk (u) (h' : u <+: p) : x i + u.sum i ≤ G * (x+(turn t).sum) i := by
      obtain ⟨w,hw,hc⟩ := cuts h' x
      rw [← hc i,hsum]
      exact hg i hi w hw
    have hlen : p.length ≤ n := (ha.length_eq.symm.le).trans hn
    apply (expense_max hi hp hk).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity)) (hq.first.finish hi)

end Shelf
end VASS.Linear.Ledger
