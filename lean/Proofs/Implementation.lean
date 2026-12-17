import Proofs.Printing

/-!
Counter implementations may forget the split of a readable pair. A complete
implementation can realize the requested output from *every* representation
of the input. This quantifier is needed at each iteration of a star.
-/

namespace VASS

variable {A B C X Y ι : Type} {V : (X → ℕ) → Prop} {W : (Y → ℕ) → Prop}

structure Implements (read : A → B) (p : Action A) (q : Action B) : Prop where
  sound : ∀ ⦃a b⦄, p a b → q (read a) (read b)
  full : ∀ ⦃a y⦄, q (read a) y → ∃ b, p a b ∧ read b = y

namespace Implements

variable {f : A → B} {g : B → C} {p p' : Action A} {q q' : Action B} {r : Action C}

theorem trans (h : Implements f p q) (h' : Implements g q r) : Implements (g ∘ f) p r := by
  refine ⟨fun _ _ hp => h'.sound (h.sound hp),?_⟩
  intro a z e
  obtain ⟨y,hy,rfl⟩ := h'.full (a := f a) e
  obtain ⟨b,hb,rfl⟩ := h.full hy
  exact ⟨b,hb,rfl⟩

theorem skip (f : A → B) : Implements f Eq Eq :=
  ⟨fun _ _ h => congrArg f h, fun a _ h => ⟨a,rfl,h⟩⟩

theorem seq (h : Implements f p q) (h' : Implements f p' q') :
    Implements f (p.seq p') (q.seq q') := by
  constructor
  · rintro a b ⟨c,e,e'⟩
    exact ⟨_,h.sound e,h'.sound e'⟩
  · rintro a y ⟨z,e,e'⟩
    obtain ⟨c,hc,rfl⟩ := h.full e
    obtain ⟨b,hb,rfl⟩ := h'.full e'
    exact ⟨b,⟨c,hc,hb⟩,rfl⟩

theorem alt (h : Implements f p q) (h' : Implements f p' q') :
    Implements f (p.alt p') (q.alt q') := by
  constructor
  · rintro _ _ (e | e)
    · exact .inl (h.sound e)
    · exact .inr (h'.sound e)
  · rintro a y (e | e)
    · obtain ⟨b,hb,rfl⟩ := h.full e
      exact ⟨b,.inl hb,rfl⟩
    · obtain ⟨b,hb,rfl⟩ := h'.full e
      exact ⟨b,.inr hb,rfl⟩

theorem star (h : Implements f p q) : Implements f p.star q.star := by
  refine ⟨fun _ _ h' => Action.liftStar f h.sound h',?_⟩
  intro a y e
  induction e with
  | refl => exact ⟨a,.refl,rfl⟩
  | tail _ step ih =>
    obtain ⟨c,hc,rfl⟩ := ih
    obtain ⟨b,hb,rfl⟩ := h.full step
    exact ⟨b,hc.tail hb,rfl⟩

theorem rep (h : Implements f p q) (n : ℕ) : Implements f (p.rep n) (q.rep n) := by
  induction n with
  | zero => exact skip f
  | succ n ih => exact h.seq ih

theorem bounded (h : Implements f p q) (n : ℕ) :
    Implements f (p.bounded n) (q.bounded n) := by
  constructor
  · rintro _ _ ⟨j,hj,e⟩
    exact ⟨j,hj,(h.rep j).sound e⟩
  · rintro _ _ ⟨j,hj,e⟩
    obtain ⟨b,hb,rfl⟩ := (h.rep j).full e
    exact ⟨b,⟨j,hj,hb⟩,rfl⟩

end Implements

/-- Uniform program families on a specified physical representation. -/
def Writes (V : (X → ℕ) → Prop) (read : Vec ι → A) (p : X → Action A) : Prop :=
  ∃ c : X → Program ι, Printable V c ∧ ∀ x, Implements read (c x).Run (p x)

namespace Writes

variable {f : Vec ι → A} {p q : X → Action A}

theorem const (a : Program ι) {r : Action A} (h : Implements f a.Run r) :
    Writes V f (fun _ => r) := ⟨fun _ => a,.const _,fun _ => h⟩

theorem skip : Writes V f (fun _ => Eq) := const .skip (.skip f)

theorem empty : Writes V f (fun _ _ _ => False) :=
  const .empty ⟨fun _ _ h => h,fun _ _ h => False.elim h⟩

theorem congr (a : Writes V f p) (e : ∀ x y z, p x y z ↔ q x y z) : Writes V f q := by
  rwa [show q = p from funext fun x => funext fun y => funext fun z => propext (e x y z).symm]

theorem subst (a : Writes V f p) {u : Y → X}
    (h : ∀ g, V g → Arithmetic W (g ∘ u)) : Writes W f (p ∘ u) := by
  obtain ⟨c,hc,h'⟩ := a
  exact ⟨c ∘ u,hc.subst h,fun y => h' (u y)⟩

theorem refine (a : Writes V f p) {g : A → B} {r : X → Action B}
    (h : ∀ x, Implements g (p x) (r x)) : Writes V (g ∘ f) r := by
  obtain ⟨c,hc,h'⟩ := a
  exact ⟨c,hc,fun x => (h' x).trans (h x)⟩

theorem seq (a : Writes V f p) (b : Writes V f q) :
    Writes V f (fun x => (p x).seq (q x)) := by
  obtain ⟨c,hc,hc'⟩ := a
  obtain ⟨d,hd,hd'⟩ := b
  exact ⟨_,hc.seq hd,fun x => (hc' x).seq (hd' x)⟩

theorem alt (a : Writes V f p) (b : Writes V f q) :
    Writes V f (fun x => (p x).alt (q x)) := by
  obtain ⟨c,hc,hc'⟩ := a
  obtain ⟨d,hd,hd'⟩ := b
  exact ⟨_,hc.alt hd,fun x => (hc' x).alt (hd' x)⟩

theorem star (a : Writes V f p) : Writes V f (fun x => (p x).star) := by
  obtain ⟨c,hc,hc'⟩ := a
  exact ⟨_,hc.star,fun x => (hc' x).star⟩

theorem copies (a : Writes V f p) {n : X → ℕ} (hn : Arithmetic V n) :
    Writes V f (fun x => (p x).rep (n x)) := by
  obtain ⟨c,hc,hc'⟩ := a
  refine ⟨_,hc.copies hn,fun x => ?_⟩
  rw [Program.run_copies]
  exact (hc' x).rep _

theorem bounded (a : Writes V f p) {n : X → ℕ} (hn : Arithmetic V n) :
    Writes V f (fun x => (p x).bounded (n x)) := by
  obtain ⟨c,hc,hc'⟩ := a
  refine ⟨_,((Printable.const Program.skip).alt hc).copies hn,fun x => ?_⟩
  rw [Program.run_bounded]
  exact (hc' x).bounded _

def descending (p : ℕ → Action A) : ℕ → Action A
  | 0 => Eq
  | n+1 => (p n).seq (descending p n)

theorem down {p : X × ℕ → Action A} (a : Writes (withIndex V) f p)
    {n : X → ℕ} (hn : Arithmetic V n) :
    Writes V f (fun x => descending (fun j => p (x,j)) (n x)) := by
  obtain ⟨c,hc,hc'⟩ := a
  refine ⟨_,hc.down hn,fun x => ?_⟩
  dsimp only
  induction n x with
  | zero => exact .skip f
  | succ j ih => exact (hc' (x,j)).seq ih

end Writes
end VASS
