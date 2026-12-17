import Proofs.Complexity.Micro

namespace VASS.TapeMachine.Sim

open Function

variable {q : ℕ} (M : TapeMachine q) (s : Bool) (p : Fin q)

theorem drain_all (h b d : Bool) (a x c : ℕ) :
    Steps M (.drain s p h b d,regs s a x c) (afterDrain M s p h b d,regs s (a+c) x 0)
      (2*c+1) := by
  induction c generalizing a with
  | zero => exact Steps.one (by simp [advance,code])
  | succ c ih =>
    have e : Steps M (.drain s p h b d,regs s a x (c+1))
        (.drain s p h b d,regs s (a+1) x c) 2 := by
      exact ⟨2,le_rfl,by simp [iterate_succ_apply,advance,code]⟩
    rw [show a+(c+1) = a+1+c by omega]
    exact (e.trans (ih _)).more (by omega)

theorem pop_pairs (b : Bool) (a x c : ℕ) :
    Steps M (.pop s p false,regs s (2*a+b.toNat) x c)
      (.drain s p false b true,regs s 0 x (c+a)) (3*a+2) := by
  induction a generalizing c with
  | zero =>
    cases b
    · exact ⟨1,by decide,by simp [advance,code]⟩
    · exact ⟨2,by decide,by simp [iterate_succ_apply,advance,code]⟩
  | succ a ih =>
    have e : Steps M (.pop s p false,regs s (2*(a+1)+b.toNat) x c)
        (.pop s p false,regs s (2*a+b.toNat) x (c+1)) 3 := by
      rw [show 2*(a+1)+b.toNat = 2*a+b.toNat+1+1 by omega]
      exact ⟨3,le_rfl,by simp [iterate_succ_apply,advance,code]⟩
    rw [show c+(a+1) = c+1+a by omega]
    exact (e.trans (ih _)).more (by omega)

theorem pop_bit (b : Bool) (a x : ℕ) :
    Steps M (.pop s p false,regs s (2*a+b.toNat) x 0)
      (afterPop M s p b,regs s a x 0) (5*a+3) := by
  have e := pop_pairs M s p b a x 0
  rw [Nat.zero_add] at e
  have g := drain_all M s p false b true 0 x a
  rw [Nat.zero_add] at g
  exact (e.trans g).more (by omega)

theorem push_pairs (h b : Bool) (a x c : ℕ) :
    Steps M (.push s p h b,regs s a x c)
      (.drain s p h b false,regs s 0 x (c+2*a)) (3*a+1) := by
  induction a generalizing c with
  | zero => exact ⟨1,by decide,by simp [advance,code]⟩
  | succ a ih =>
    have e : Steps M (.push s p h b,regs s (a+1) x c)
        (.push s p h b,regs s a x (c+1+1)) 3 :=
      ⟨3,le_rfl,by simp [iterate_succ_apply,advance,code]⟩
    rw [show c+2*(a+1) = c+1+1+2*a by omega]
    exact (e.trans (ih _)).more (by omega)

theorem push_bit (h b : Bool) (a x : ℕ) :
    Steps M (.push s p h b,regs s a x 0)
      (afterPush p h,regs s (2*a+b.toNat) x 0) (7*a+3) := by
  have e := push_pairs M s p h b a x 0
  rw [Nat.zero_add] at e
  have g := drain_all M s p h b false 0 x (2*a)
  rw [Nat.zero_add] at g
  have u : Steps M (afterDrain M s p h b false,regs s (2*a) x 0)
      (afterPush p h,regs s (2*a+b.toNat) x 0) 1 := by
    cases b
    · exact Steps.refl.more (by decide)
    · exact Steps.one (by simp [afterDrain,advance,code])
  exact ((e.trans g).trans u).more (by omega)

def bits : Word → ℕ
  | [] => 0
  | b::w => 2*bits w+b.toNat

theorem bits_encode (w : Word) : bits (w ++ [true]) = encode w := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [List.cons_append,bits,ih,encode]

theorem bits_head (w : Word) : bits w = 2*bits w.tail+(w.headD false).toNat := by cases w <;> rfl

theorem pop_word (w : Word) (x : ℕ) :
    Steps M (.pop s p false,regs s (bits w) x 0)
      (afterPop M s p (w.headD false),regs s (bits w.tail) x 0) (5*bits w.tail+3) := by
  rw [bits_head w]
  exact pop_bit M s p _ _ _

end VASS.TapeMachine.Sim
