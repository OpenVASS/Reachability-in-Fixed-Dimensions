import Proofs.Transfers
import Mathlib.Tactic.Linarith

/-!
Costed two-register computations and their simulations by ordinary counters.
Every real test removes one token of the available test count. A false test
permanently falls short of its maximum debit.
-/

namespace VASS

abbrev Pool := ℕ × ℕ × ℕ × ℕ × ℕ
def poolRead := pairRead one read4

namespace Pool

abbrev count (x : Pool) := x.1
abbrev debit (x : Pool) := x.2.1
abbrev free (x : Pool) := x.2.2.1
abbrev regs (x : Pool) := x.2.2.2
def cap (x : Pool) := x.free + tot2 x.regs

/-- Encoding of the two registers with the complementary capacity present. -/
def pack (c z d : ℕ) (a : Pair) : Pool := (z,d,c - tot2 a,a)

theorem cap_pack {c z d : ℕ} {a : Pair} (h : tot2 a ≤ c) :
    (pack c z d a).cap = c := Nat.sub_add_cancel h

theorem eta (x : Pool) : pack x.cap x.count x.debit x.regs = x := by
  simp [pack,cap]

end Pool

/-- A source relation with the number of zero tests as the last index. -/
abbrev Cost := Pair → Pair → ℕ → Prop

namespace Cost

def seq (p q : Cost) : Cost := fun a b n =>
  ∃ x i j, p a x i ∧ q x b j ∧ n = i+j

def alt (p q : Cost) : Cost := fun a b n => p a b n ∨ q a b n

inductive star (p : Cost) (a : Pair) : Pair → ℕ → Prop
  | refl : star p a a 0
  | tail {b c i j} : star p a b i → p b c j → star p a c (i+j)

theorem star.trans {p : Cost} {a b c : Pair} {i j : ℕ} (h : p.star a b i)
    (h' : p.star b c j) : p.star a c (i+j) := by
  induction h' with
  | refl => exact h
  | tail _ e ih =>
    rw [← Nat.add_assoc]
    exact .tail ih e

theorem star.single {p : Cost} {a b : Pair} {i : ℕ} (h : p a b i) : p.star a b i := by
  simpa only [Nat.zero_add] using star.tail .refl h

def pure (p : Action Pair) : Cost := fun a b n => p a b ∧ n = 0

def ident : Cost := pure Eq
def fail : Cost := fun _ _ _ => False

theorem pure_star {p : Action Pair} {a b : Pair} {n : ℕ} :
    (pure p).star a b n ↔ pure p.star a b n := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨.refl,rfl⟩
    | tail _ e ih => exact ⟨ih.1.tail e.1,by rw [ih.2,e.2]⟩
  · rintro ⟨e,rfl⟩
    induction e with
    | refl => exact .refl
    | tail _ e ih => exact .tail (j := 0) ih ⟨e,rfl⟩

end Cost

def bill (r c n : ℕ) := 2 * r * c * n

theorem bill_add (r c m n : ℕ) : bill r c (m+n) = bill r c m + bill r c n :=
  Nat.mul_add _ _ _

structure Meter (r : ℕ) (p : Action Pool) (T : Cost) : Prop where
  sound : ∀ ⦃x y⦄, p x y → ∃ n, x.cap = y.cap ∧ x.count = y.count + n ∧
    x.debit ≤ y.debit + bill r x.cap n ∧
    (x.debit = y.debit + bill r x.cap n → T x.regs y.regs n)
  full : ∀ ⦃a b n⦄, T a b n → ∃ m, tot2 a ≤ m ∧ tot2 b ≤ m ∧
    ∀ c z d, m ≤ c →
      p (Pool.pack c (z+n) (d + bill r c n) a) (Pool.pack c z d b)

namespace Meter

variable {p q : Action Pool} {T U : Cost} {r : ℕ}

theorem congr (h : Meter r p T) (e : ∀ a b n, T a b n ↔ U a b n) : Meter r p U := by
  rwa [show U = T from funext fun a => funext fun b => funext fun n => propext (e a b n).symm]

theorem id : Meter r Eq Cost.ident := by
  constructor
  · rintro x _ rfl
    exact ⟨0,rfl,rfl,le_rfl,fun _ => ⟨rfl,rfl⟩⟩
  · rintro a _ _ ⟨rfl,rfl⟩
    exact ⟨_,le_rfl,le_rfl,fun _ _ _ _ => rfl⟩

theorem seq (h : Meter r p T) (g : Meter r q U) :
    Meter r (p.seq q) (T.seq U) := by
  constructor
  · rintro x z ⟨y,e,f⟩
    obtain ⟨i,hi,ci,di,ei⟩ := h.sound e
    obtain ⟨j,hj,cj,dj,ej⟩ := g.sound f
    rw [← hi] at dj ej
    refine ⟨i+j,hi.trans hj,by omega,?_,?_⟩
    · rw [bill_add]; omega
    · rw [bill_add]
      intro he
      exact ⟨y.regs,i,j,ei (by omega),ej (by omega),rfl⟩
  · rintro a b _ ⟨y,i,j,e,f,rfl⟩
    obtain ⟨m,ha,_,hm⟩ := h.full e
    obtain ⟨k,_,hb,hk⟩ := g.full f
    refine ⟨max m k,by omega,by omega,fun c z d hc => ?_⟩
    rw [bill_add, Nat.add_comm i, Nat.add_comm (bill r c i), ← Nat.add_assoc, ← Nat.add_assoc]
    exact ⟨_,hm _ _ _ (by omega),hk _ _ _ (by omega)⟩

theorem alt (h : Meter r p T) (g : Meter r q U) :
    Meter r (p.alt q) (T.alt U) := by
  constructor
  · rintro x y (e | e)
    · obtain ⟨n,hc,hz,hd,he⟩ := h.sound e
      exact ⟨n,hc,hz,hd,fun a => .inl (he a)⟩
    · obtain ⟨n,hc,hz,hd,he⟩ := g.sound e
      exact ⟨n,hc,hz,hd,fun a => .inr (he a)⟩
  · rintro a b n (e | e)
    · obtain ⟨m,ha,hb,hm⟩ := h.full e
      exact ⟨m,ha,hb,fun c z d hc => .inl (hm c z d hc)⟩
    · obtain ⟨m,ha,hb,hm⟩ := g.full e
      exact ⟨m,ha,hb,fun c z d hc => .inr (hm c z d hc)⟩

theorem star (h : Meter r p T) : Meter r p.star T.star := by
  constructor
  · intro x y e
    induction e with
    | refl => exact ⟨0,rfl,rfl,le_rfl,fun _ => .refl⟩
    | tail _ step ih =>
      obtain ⟨i,hi,ci,di,ei⟩ := ih
      obtain ⟨j,hj,cj,dj,ej⟩ := h.sound step
      rw [← hi] at dj ej
      refine ⟨i+j,hi.trans hj,by omega,?_,?_⟩
      · rw [bill_add]; omega
      · rw [bill_add]
        intro he
        exact .tail (ei (by omega)) (ej (by omega))
  · intro a b n e
    induction e with
    | refl => exact ⟨_,le_rfl,le_rfl,fun _ _ _ _ => .refl⟩
    | @tail b b' i j _ step ih =>
      obtain ⟨m,ha,_,hm⟩ := ih
      obtain ⟨k,_,hb,hk⟩ := h.full step
      refine ⟨max m k,by omega,by omega,fun c z d hc => ?_⟩
      rw [bill_add, Nat.add_comm i, Nat.add_comm (bill r c i), ← Nat.add_assoc, ← Nat.add_assoc]
      exact .tail (hm _ _ _ (by omega)) (hk _ _ _ (by omega))

end Meter

/-- A uniform implementation of a costed source family. -/
def Sim {X : Type} (V : (X → ℕ) → Prop) (r : ℕ) (T : X → Cost) : Prop :=
  ∃ p, Writes V poolRead p ∧ ∀ x, Meter r (p x) (T x)

namespace Sim

variable {X : Type} {V : (X → ℕ) → Prop} {r : ℕ} {T U : X → Cost}

theorem congr (h : Sim V r T) (e : ∀ x a b n, T x a b n ↔ U x a b n) : Sim V r U := by
  obtain ⟨p,hp,h⟩ := h
  exact ⟨p,hp,fun x => (h x).congr (e x)⟩

theorem id : Sim V r (fun _ => Cost.ident) := ⟨_,Writes.skip,fun _ => Meter.id⟩

theorem fail : Sim V r (fun _ => Cost.fail) :=
  ⟨_,Writes.empty,fun _ => ⟨fun _ _ h => h.elim,fun _ _ _ h => False.elim h⟩⟩

theorem seq (h : Sim V r T) (g : Sim V r U) : Sim V r (fun x => (T x).seq (U x)) := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,g⟩ := g
  exact ⟨_,hp.seq hq,fun x => (h x).seq (g x)⟩

theorem alt (h : Sim V r T) (g : Sim V r U) : Sim V r (fun x => (T x).alt (U x)) := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,g⟩ := g
  exact ⟨_,hp.alt hq,fun x => (h x).alt (g x)⟩

theorem star (h : Sim V r T) : Sim V r (fun x => (T x).star) := by
  obtain ⟨p,hp,h⟩ := h
  exact ⟨_,hp.star,fun x => (h x).star⟩

theorem pure_star {p : X → Action Pair} (h : Sim V r (fun x => Cost.pure (p x))) :
    Sim V r (fun x => Cost.pure (p x).star) := h.star.congr fun _ _ _ _ => Cost.pure_star

end Sim

end VASS
