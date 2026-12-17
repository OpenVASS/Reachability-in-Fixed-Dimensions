import Proofs.Generator.Core

/-!
Physical operations on digit pairs. A command may leave an arbitrary
prefix of digits untouched. The extra pair can also exchange tokens
with the four control counters.
-/

namespace VASS.Gen

open Action

def prepend (a : Digits) (x : Core) : Core := (x.1,a ++ x.2.1,x.2.2)

@[simp] theorem prepend_nil (x : Core) : prepend [] x = x := rfl
theorem prepend_append (a b : Digits) (x : Core) :
    prepend (a++b) x = prepend a (prepend b x) := by simp [prepend]

def beneath (n : ℕ) (P : Cmd) : Cmd := fun t x y =>
  ∃ (l : Digits) (u v : Core), l.length = n ∧ x = prepend l u ∧ y = prepend l v ∧ P t u v

def affect (R : Action (ℕ × Triple)) : Cmd := fun _ x y =>
  ∃ i j l, x.2.1 = i::l ∧ y.2.1 = j::l ∧ x.2.2 = y.2.2 ∧ R (i,x.1) (j,y.1)

private def swapHead (n : ℕ) : PairLoc ⊕ Locations n → Locations (n+1)
  | .inl a => .inr (.inl a)
  | .inr (.inl a) => .inl a
  | .inr (.inr a) => .inr (.inr a)

private theorem swapHead_inj (n : ℕ) : Function.Injective (swapHead n) := by
  rintro (a|a|a) (b|b|b) <;> simp [swapHead,Sites]

private def joinHead (n : ℕ) : (PairLoc ⊕ CtrlLoc) ⊕ Sites n → Locations (n+1)
  | .inl (.inl a) => .inr (.inl a)
  | .inl (.inr a) => .inl a
  | .inr a => .inr (.inr a)

private theorem joinHead_inj (n : ℕ) : Function.Injective (joinHead n) := by
  rintro ((a|a)|a) ((b|b)|b) <;> simp [joinHead,Sites]

namespace CCode

variable {P : Cmd} {n : ℕ}

theorem under (h : CCode n P) : CCode (n+1) (beneath 1 P) := by
  intro X V top ht
  apply (h ht).mono
  intro D _ hw
  apply ((hw.right pooled).map (swapHead_inj n)).refine
    (g := fun a => prepend [a.1] a.2)
  intro i
  constructor
  · rintro ⟨j,x⟩ ⟨k,y⟩ ⟨he,h⟩
    change j = k at he
    subst k
    exact ⟨[j],x,y,rfl,rfl,rfl,h⟩
  · rintro ⟨j,x⟩ y ⟨l,u,v,hl,hx,rfl,h⟩
    obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp hl
    simp only [prepend,List.singleton_append,Prod.mk.injEq,List.cons.injEq] at hx
    have e : x = u := Prod.ext hx.1 (Prod.ext hx.2.1.2 hx.2.2)
    exact ⟨(k,v),⟨hx.2.1.1,by rw [e];exact h⟩,rfl⟩

theorem beneath (m : ℕ) (h : CCode n P) : CCode (m+n) (Gen.beneath m P) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    have he : Gen.beneath 0 P = P := by
      funext t x y
      apply propext
      constructor
      · rintro ⟨l,u,v,hl,rfl,rfl,h⟩
        rw [List.length_eq_zero_iff.mp hl];exact h
      · intro h
        exact ⟨[],x,y,rfl,rfl,rfl,h⟩
    rwa [he]
  | succ m ih =>
    rw [Nat.succ_add]
    have he : Gen.beneath (m+1) P = Gen.beneath 1 (Gen.beneath m P) := by
      funext t x y
      apply propext
      constructor
      · rintro ⟨(_|⟨i,l⟩),u,v,hl,rfl,rfl,h⟩
        · simp at hl
        · exact ⟨[i],prepend l u,prepend l v,rfl,rfl,rfl,_,_,_,Nat.succ.inj hl,rfl,rfl,h⟩
      · rintro ⟨a,u,v,ha,rfl,rfl,l,s,t,hl,rfl,rfl,h⟩
        exact ⟨a++l,s,t,by rw [List.length_append,ha,hl,Nat.add_comm],
          (prepend_append ..).symm,(prepend_append ..).symm,h⟩
    rw [he]
    exact ih.under

theorem affect {R : Action (ℕ × Triple)}
    (h : ∀ ⦃X : Type⦄ ⦃V : (X → ℕ) → Prop⦄,
      Writes V (pairRead pooled ctrlRead) (fun _ => R)) (n : ℕ) :
    CCode (n+1) (Gen.affect R) := by
  intro X V top _
  apply Multiples.all
  intro D _
  apply ((h.left (load n D)).map (joinHead_inj n)).refine
    (g := fun a => (a.1.2,a.1.1::a.2.1,a.2.2))
  intro i
  constructor
  · rintro ⟨⟨j,x⟩,l,a⟩ ⟨⟨k,y⟩,s,b⟩ ⟨he,h⟩
    change (l,a) = (s,b) at h
    cases h
    exact ⟨j,k,l,rfl,rfl,rfl,he⟩
  · rintro ⟨⟨j,x⟩,l,a⟩ ⟨y,s,b⟩ ⟨u,v,t,he,hf,hg,h⟩
    change j::l = u::t at he
    change s = v::t at hf
    change a = b at hg
    cases he
    subst s b
    exact ⟨((v,y),l,a),⟨h,rfl⟩,rfl⟩

end CCode

def dilCore (k : ℕ) (x : Core) : Core := (x.1,x.2.1,Dilation k x.2.2)

def Path (P : Action Core) (x y : Core) : Prop :=
  Multiples (fun k => P (dilCore k x) (dilCore k y))

namespace Path

variable {P R : Action Core} {x y z : Core}

theorem seq (h : Path P x y) (g : Path R y z) : Path (P.seq R) x z :=
  (Multiples.and h g).mono fun _ _ e => ⟨_,e.1,e.2⟩

theorem refl (P : Action Core) (x : Core) : Path P.star x x :=
  Multiples.all fun _ _ => .refl

theorem one (h : Path P x y) : Path P.star x y :=
  Multiples.mono h fun _ _ e => .single e

theorem trans (h : Path P.star x y) (g : Path P.star y z) : Path P.star x z :=
  (Multiples.and h g).mono fun _ _ e => e.1.trans e.2

theorem mono (h : Path P x y) (g : ∀ ⦃a b⦄, P a b → R a b) : Path R x y :=
  Multiples.mono h fun _ _ e => g e

theorem beneath {P : Cmd} {t : ℕ} (a : Digits) (h : Path (P t) x y) :
    Path (Gen.beneath a.length P t) (prepend a x) (prepend a y) :=
  Multiples.mono h fun _ _ e => ⟨a,_,_,rfl,rfl,rfl,e⟩

theorem localize {P : Local} {t : ℕ} {u v : Triple} {a b : Bank} {l : Digits}
    (h : Realize (P (l ++ [t])) (u,a) (v,b)) :
    Path (Gen.localize P t) (u,l,a) (v,l,b) :=
  Multiples.mono h fun _ _ e => ⟨rfl,e⟩

end Path

def cut : Cmd := affect (take 1 ⊗ₐ keep)

theorem cut_code (n : ℕ) : CCode (n+1) cut :=
  CCode.affect (fun {_ _} => pooled_take.tensor Writes.skip) _

def increase (κ : ℕ) (x y : ℕ × Triple) : Prop :=
  ∃ m, y.1 = x.1 + κ + m ∧ x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 ∧ x.2.2.2 = y.2.2.2+m

theorem increase_code (κ n : ℕ) : CCode (n+1) (affect (increase κ)) := by
  apply CCode.affect _ n
  intro X V
  have hw := ((pooled_put (V := V)).copies (.const κ)).left ctrlRead
  apply (hw.seq (pooled_put.tensor (idle.tensor (idle.tensor pooled_take))).star).congr
  rintro i ⟨y,h,a,r⟩ ⟨y',h',a',r'⟩
  simp only [increase,Action.seq,star_iff,tensor_rep,put_rep,keep_rep,take_rep,Nat.one_mul,
    Action.left,tensor,put,take,keep]
  constructor
  · rintro ⟨⟨j,u,v,w⟩,⟨rfl,e⟩,m,g,g₁,g₂,g₃⟩
    cases e
    exact ⟨m,g,g₁,g₂,g₃⟩
  · rintro ⟨m,g,g₁,g₂,g₃⟩
    exact ⟨(y+κ,h,a,r),⟨rfl,rfl⟩,m,g,g₁,g₂,g₃⟩

end VASS.Gen
