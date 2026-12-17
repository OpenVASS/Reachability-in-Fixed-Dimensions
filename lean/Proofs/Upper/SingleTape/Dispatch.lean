import Proofs.Upper.SingleTape.Basic

/-! A network dispatches a finished block directly to the start of the
next block or to a final answer on the very same tape move. -/

namespace VASS.SingleTape

structure Network (Q S A : Type) where
  start : Q
  work : Q → Block S A
  next : Q → A → Q ⊕ Bool

namespace Network

variable {Q S A : Type}

def loc (p : Network Q S A) : Q ⊕ Bool → (Q × S) ⊕ Bool
  | .inl q => .inl (q, (p.work q).start)
  | .inr b => .inr b

private def embed (p : Network Q S A) (q : Q) : S ⊕ A → (Q × S) ⊕ Bool
  | .inl s => .inl (q, s)
  | .inr a => p.loc (p.next q a)

def compile (p : Network Q S A) : Block (Q × S) Bool where
  start := (p.start, (p.work p.start).start)
  transition qs b :=
    let (t, c, d) := (p.work qs.1).transition qs.2 b
    (p.embed qs.1 t, c, d)

private theorem lift_path (p : Network Q S A) (q : Q)
    {x y : Strip} {s t : S ⊕ A} {n : ℕ} (h : Path (p.work q) n s x t y) :
    Path p.compile n (p.embed q s) x (p.embed q t) y := by
  induction h with
  | refl => exact .refl
  | one h =>
    apply Path.one
    simp only [compile, embed, h]
  | seq _ _ ih₁ ih₂ => exact ih₁.seq ih₂
  | more _ hn ih => exact ih.more hn

theorem step (p : Network Q S A) (q : Q) {x y : Strip} {a : A} {n : ℕ}
    (h : Executes (p.work q) n x a y) :
    Path p.compile n (p.loc (.inl q)) x (p.loc (p.next q a)) y :=
  p.lift_path q h

end Network

end VASS.SingleTape
