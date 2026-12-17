import Proofs.Transducer.Layout

/-! Executions of structured code give instruction paths of the same
length. The induction includes the input cursor and the output word. -/

namespace VASS.Printer

theorem Run.steps {p t x y u v w} (h : Run p t x y u v w)
    {l d b} (hd : Valid l d b) (hl : l.length = x.length)
    {f : Table} {j k} (hf : Linked f p l d j k) :
    Steps f t j k (place l x b) (place l y b) u v w := by
  induction h generalizing l d b j k with
  | more _ e ih => exact (ih hd hl hf).more e
  | stay => exact .jump hf
  | @inc a x u =>
    cases l with
    | nil => simp at hl
    | cons i l =>
      rw [Linked,List.headD_cons] at hf
      have he := Steps.inc (x := place (i::l) (a::x) b) (u := u) hf
      rw [hd.head,hd.write] at he
      exact he
  | @dec a x u =>
    cases l with
    | nil => simp at hl
    | cons i l =>
      rw [Linked,List.headD_cons] at hf
      have he := Steps.dec (x := place (i::l) (a::x) b) (u := u) hf
      rw [hd.head,hd.write] at he
      exact he
  | emit => exact .emit hf
  | seq h _ i e =>
    rw [Linked] at hf
    exact (i hd hl hf.1).seq (e hd (hl.trans h.length.symm) hf.2)
  | stop =>
    cases l with
    | nil => simp at hl
    | cons i l =>
      rw [Linked,List.headD_cons] at hf
      exact .zero hf.1 hd.head
  | @again p a t s x y z u v w o r h _ i e =>
    cases l with
    | nil => simp at hl
    | cons m l =>
      have hr := e hd (hl.trans h.length.symm) hf
      rw [Linked,List.headD_cons] at hf
      have he := Steps.take (x := place (m::l) ((a+1)::x) b) (u := u) hf.1
        (by rw [hd.head];omega)
      rw [hd.head,hd.write,Nat.add_sub_cancel] at he
      exact (he.seq (i hd hl hf.2)).seq hr
  | yes _ i =>
    cases l with
    | nil => simp at hl
    | cons m l =>
      rw [Linked,List.headD_cons] at hf
      exact (Steps.zero hf.1 hd.head).seq (i hd hl hf.2.1)
  | no _ i =>
    cases l with
    | nil => simp at hl
    | cons m l =>
      rw [Linked,List.headD_cons] at hf
      refine (Steps.pos hf.1 ?_).seq (i hd hl hf.2.2)
      rw [hd.head];omega
  | done =>
    rw [Linked] at hf
    exact .done hf.1
  | @read p q a t s x y z u v w o r h _ i e =>
    have hr := e hd (hl.trans h.length.symm) hf
    rw [Linked] at hf
    refine ((Steps.read (b := a) hf.1).seq (i hd hl ?_)).seq hr
    cases a
    · exact hf.2.1
    · exact hf.2.2
  | under _ i =>
    cases l with
    | nil => simp at hl
    | cons m l =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at hl
      exact i (hd.tail _) hl hf
  | swap _ i =>
    match l with
    | [] | [_] => simp at hl
    | m::n::l =>
      rw [Linked,flip] at hf
      rw [← hd.exchange,← hd.exchange]
      exact i hd.flip hl hf
  | fresh _ i =>
    have he := i hd.fresh (by simpa using hl) hf
    simpa only [hd.alloc] using he

end VASS.Printer
