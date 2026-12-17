import Proofs.Upper.SingleTape.Basic

/-! Include a block in either side of a larger control set,
or change its returned value while preserving the tape actions. -/

namespace VASS.SingleTape

variable {S T A B : Type}

private def retag (p : Block S A) (embed : S → T) (recover : T → Option S)
    (f : A → B) : Block T B where
  start := embed p.start
  transition t bit :=
    match recover t with
    | none => (.inl (embed p.start), bit, true)
    | some s =>
      let (z, write, right) := p.transition s bit
      (Sum.map embed f z, write, right)

private theorem retag_path {p : Block S A} (embed : S → T) (recover : T → Option S)
    (f : A → B) (hr : ∀ s, recover (embed s) = some s)
    {n : ℕ} {s t : S ⊕ A} {x y : Strip} (h : Path p n s x t y) :
    Path (retag p embed recover f) n (Sum.map embed f s) x (Sum.map embed f t) y := by
  induction h with
  | refl => exact .refl
  | one h =>
    apply Path.one
    simp only [retag, hr, h]
  | seq _ _ ih₁ ih₂ => exact ih₁.seq ih₂
  | more _ hn ih => exact ih.more hn

def Block.left (p : Block S A) (T : Type) : Block (S ⊕ T) A :=
  retag p Sum.inl (Sum.elim some (fun _ => none)) id

def Block.right (p : Block S A) (T : Type) : Block (T ⊕ S) A :=
  retag p Sum.inr (Sum.elim (fun _ => none) some) id

def Block.map (p : Block S A) (f : A → B) : Block S B :=
  retag p id some f

namespace Executes

variable {p : Block S A} {n : ℕ} {x y : Strip} {a : A}

theorem left (h : Executes p n x a y) (T : Type) : Executes (p.left T) n x a y :=
  retag_path Sum.inl (Sum.elim some (fun _ => none)) id (fun _ => rfl) h

theorem right (h : Executes p n x a y) (T : Type) : Executes (p.right T) n x a y :=
  retag_path Sum.inr (Sum.elim (fun _ => none) some) id (fun _ => rfl) h

theorem map (h : Executes p n x a y) (f : A → B) : Executes (p.map f) n x (f a) y :=
  retag_path id some f (fun _ => rfl) h

end Executes
end VASS.SingleTape
