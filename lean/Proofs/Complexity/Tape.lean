import Proofs.Complexity.Stack
import Proofs.Complexity.Bounds

/-! Simulate a binary-tape decider, including its running time. -/

namespace VASS.TapeMachine.Sim

open Function

variable {q : ℕ} (M : TapeMachine q)

def represent (x : Config q) : SmallConfig q :=
  (.enter x.1,regs true (bits x.2.2) (bits x.2.1) 0)

theorem tail_le (w : Word) : bits w.tail ≤ bits w := by
  have := bits_head w;omega

theorem travel (x : Config q) :
    Steps M (represent x) (represent (M.next x)) (50*(bits x.2.1 + bits x.2.2 + 1)) := by
  rcases x with ⟨p,l,r⟩
  cases h : M.halt p with
  | some b =>
    simp only [next,h]
    exact Steps.refl.more (Nat.zero_le _)
  | none =>
    have e : Steps M (represent (p,l,r)) (.pop true p false,regs true (bits r) (bits l) 0) 1 :=
      Steps.one (by simp [represent,advance,code,h])
    have g := e.trans (pop_word M true p r (bits l))
    obtain ⟨p',b,d,h'⟩ := (show ∃ a b d, M.transition p (r.headD false) = (a,b,d) from
      ⟨_,_,_,rfl⟩)
    have hl := tail_le l
    have hr := tail_le r
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    cases d with
    | true =>
      simp only [afterPop,h',if_true] at g
      have u := push_bit M false p' false b (bits l) (bits r.tail)
      simp only [represent,next,h,h',if_true,bits]
      rw [regs_flip false,regs_flip false] at u
      exact (g.trans u).more (by omega)
    | false =>
      simp only [afterPop,h',if_true,Bool.false_eq_true,if_false] at g
      have u := push_bit M true p' true b (bits r.tail) (bits l)
      have v := pop_word M false p' l (2*bits r.tail+b.toNat)
      rw [regs_flip false,regs_flip false] at v
      have w := push_bit M true p' false (l.headD false) (2*bits r.tail+b.toNat) (bits l.tail)
      simp only [represent,next,h,h',Bool.false_eq_true,if_false,bits]
      exact (((g.trans u).trans v).trans w).more (by omega)

theorem bits_lt (w : Word) : bits w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [bits,List.length_cons,pow_succ]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem span (w : Word) (t : ℕ) :
    let x := M.next^[t] (M.initial w)
    x.2.1.length ≤ 2*w.length+2+2*t ∧ x.2.2.length ≤ 2*w.length+2+2*t := by
  induction t with
  | zero => simp [initial,inputBits];omega
  | succ t ih =>
    dsimp only at *
    rw [iterate_succ_apply']
    generalize M.next^[t] (M.initial w) = x at *
    unfold next
    split
    · omega
    · simp only
      split <;> simp only [List.length_cons,List.length_tail] <;> omega

def overhead (n t : ℕ) := 50*(2^(2*n+2+2*t)+2^(2*n+2+2*t)+1)

theorem run (w : Word) (t : ℕ) :
    Steps M (represent (M.initial w)) (represent (M.next^[t] (M.initial w)))
      (t * overhead w.length t) := by
  suffices h : ∀ i ≤ t, Steps M (represent (M.initial w))
      (represent (M.next^[i] (M.initial w))) (i * overhead w.length t) from h _ le_rfl
  intro i hi
  induction i with
  | zero => rw [Nat.zero_mul];exact Steps.refl
  | succ i ih =>
    rw [iterate_succ_apply',Nat.succ_mul]
    apply (ih (by omega)).trans
    apply (travel M _).more
    obtain ⟨hl,hr⟩ := span M w i
    unfold overhead
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_right
    exact Nat.add_le_add ((bits_lt _).le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      ((bits_lt _).le.trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem initial_ok (w : Word) :
    number (represent (M.initial w)) = (compiled M).initial w := by
  refine Prod.ext rfl ?_
  simp only [number,represent,initial,Machine.initial,compiled,bits_encode]
  funext i
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))) <;> rfl

theorem final_ok {x : Config q} {b : Bool} (h : M.halt x.1 = some b) :
    (compiled M).code (number (represent x)).1 = .halt b := by
  simp [compiled,number,represent,Equiv.symm_apply_apply,code,h]

theorem agrees {w : Word} {t s : ℕ} {b : Bool} (h : M.answers w t b)
    (hs : t*overhead w.length t ≤ s) : (compiled M).answers w s b := by
  obtain ⟨i,hi,he⟩ := steps_number M (run M w t)
  rw [initial_ok] at he
  let y := number (represent (M.next^[t] (M.initial w)))
  have hy : (compiled M).code y.1 = .halt b := final_ok M h
  have hf : (compiled M).next y = y := by unfold Machine.next;rw [hy]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (hi.trans hs)
  rw [Machine.answers,hj,Nat.add_comm,iterate_add_apply,he]
  change (compiled M).code (((compiled M).next^[j] y).1) = .halt b
  rw [iterate_fixed hf]
  exact hy

open Bounds

theorem absorb {k : ℕ} (hk : 3 ≤ k) (c : ℕ) :
    ∃ d, ∀ n, timeBound k c n * overhead n (timeBound k c n) ≤ timeBound k d n := by
  have ht : Within (time hk) (timeBound k c) := ⟨c,fun _ => le_rfl⟩
  have hn : Within (time hk) id :=
    ht.lower fun n => (Nat.le_add_right n c).trans ((pad_ge _ _ _).trans (le_F _ _))
  have he := (Within.const 2).pow ((((Within.const 2).mul hn).add (.const 2)).add ((Within.const 2).mul ht))
  exact ht.mul ((Within.const 50).mul ((he.add he).add (.const 1)))

end VASS.TapeMachine.Sim

namespace VASS

theorem TapeTime.inClass {k : ℕ} (hk : 3 ≤ k) {L : Word → Prop} (h : TapeTime k L) :
    InClass k L := by
  obtain ⟨q,c,M,dec⟩ := h
  obtain ⟨d,hd⟩ := TapeMachine.Sim.absorb hk c
  refine ⟨_,_,d,TapeMachine.Sim.compiled M,fun w => ?_⟩
  obtain ⟨b,hb,hb'⟩ := dec w
  exact ⟨_,TapeMachine.Sim.agrees M hb (hd w.length),hb'⟩

end VASS
