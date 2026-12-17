import Proofs.Generator.Phases
import Proofs.Generator.Price

/-!
The four argument counters are h, I and the two slots for r. A state
reads z as I+r. The other coordinates are the digit pairs and the bank.
A local operation fixes all digits, with the top digit supplied by the
printer. This permits analysis of loops with the digit list fixed.
-/

namespace VASS.Gen

open Action

abbrev CtrlLoc := Unit ⊕ Unit ⊕ PairLoc
abbrev Locations (n : ℕ) := CtrlLoc ⊕ Sites n
abbrev Core := Triple × Mem
abbrev Cmd := ℕ → Action Core

def ctrlRead := pairRead one (pairRead one pooled)
def coreRead (n D : ℕ) := pairRead ctrlRead (load n D)

def CCode (n : ℕ) (R : Cmd) : Prop :=
  ∀ ⦃X : Type⦄ ⦃V : (X → ℕ) → Prop⦄ ⦃top : X → ℕ⦄, Arithmetic V top →
    Multiples (fun D => Writes V (coreRead n D) (fun i => R (top i)))

namespace CCode

variable {n : ℕ} {R S : Cmd}

theorem seq (h : CCode n R) (g : CCode n S) : CCode n (fun t => (R t).seq (S t)) :=
  fun {_ _ _} ht => ((h ht).and (g ht)).mono fun _ _ e => e.1.seq e.2

theorem alt (h : CCode n R) (g : CCode n S) : CCode n (fun t => (R t).alt (S t)) :=
  fun {_ _ _} ht => ((h ht).and (g ht)).mono fun _ _ e => e.1.alt e.2

theorem star (h : CCode n R) : CCode n (fun t => (R t).star) :=
  fun {_ _ _} ht => (h ht).mono fun _ _ e => e.star

end CCode

abbrev State := Triple × Bank
abbrev Local := Digits → Action State

def localize (R : Local) : Cmd := fun t x y =>
  x.2.1 = y.2.1 ∧ R (x.2.1 ++ [t]) (x.1,x.2.2) (y.1,y.2.2)

def LCode (R : Local) : Prop := ∀ n, CCode n (localize R)

def argument (u : Triple) := u.2.1 + u.2.2
def step (R : Round) (u : Action Triple) : Local := fun l x y =>
  u x.1 y.1 ∧ R x.1.2.2 l x.2 y.2

def control (u : Action Triple) : Local := step (fun _ _ => Eq) u
def charge (P : Round) : Local := step P Eq
def finish (P : Pay) : Local := charge fun _ l => P l

private def regroup (n : ℕ) :
    Unit ⊕ Unit ⊕ PairLoc ⊕ Sites n → Locations n
  | .inl a => .inl (.inl a)
  | .inr (.inl a) => .inl (.inr (.inl a))
  | .inr (.inr (.inl a)) => .inl (.inr (.inr a))
  | .inr (.inr (.inr a)) => .inr a

private theorem regroup_inj (n : ℕ) : Function.Injective (regroup n) := by
  rintro (a|a|a|a) (b|b|b|b) <;> simp [regroup]

private def rearrange (x : ℕ × ℕ × Stage) : Core :=
  ((x.1,x.2.1,x.2.2.1),x.2.2.2)

namespace LCode

variable {R S : Local} {P : Round} {u : Action Triple}

theorem seq (h : LCode R) (g : LCode S) : LCode (fun l => (R l).seq (S l)) := by
  intro n X V top ht
  apply ((h n).seq (g n) ht).mono
  intro D _ hw
  apply hw.congr
  intro i x y
  constructor
  · rintro ⟨z,⟨he,hz⟩,hf,hy⟩
    rw [← he] at hy
    exact ⟨he.trans hf,_,hz,hy⟩
  · rintro ⟨he,⟨u,b⟩,hz,hy⟩
    exact ⟨(u,x.2.1,b),⟨rfl,hz⟩,he,hy⟩

theorem star (h : LCode R) : LCode (fun l => (R l).star) := by
  intro n X V top ht
  apply ((h n).star ht).mono
  intro D _ hw
  apply hw.congr
  rintro i ⟨u,l,a⟩ ⟨v,s,b⟩
  constructor
  · intro e
    generalize hy : ((v,s,b) : Core) = y at e ⊢
    clear hy
    induction e with
    | refl => exact ⟨rfl,.refl⟩
    | tail _ e ih =>
      obtain ⟨he,h⟩ := e
      rw [← ih.1] at h
      exact ⟨ih.1.trans he,ih.2.tail h⟩
  · rintro ⟨he,h⟩
    change l = s at he
    subst s
    exact Action.liftStar (p := R (l ++ [top i])) (q := localize R (top i))
      (fun x => (x.1,l,x.2)) (fun _ _ h => ⟨rfl,h⟩) h

theorem control (h : ∀ ⦃X : Type⦄ ⦃V : (X → ℕ) → Prop⦄, Writes V ctrlRead (fun _ => u)) :
    LCode (Gen.control u) := by
  intro n X V top _
  apply Multiples.all
  intro D _
  apply (h.left (load n D)).congr
  intro i x y
  change u x.1 y.1 ∧ x.2 = y.2 ↔ x.2.1 = y.2.1 ∧ u x.1 y.1 ∧ x.2.2 = y.2.2
  rw [Prod.ext_iff,and_left_comm]

theorem charge (h : SCode P) : LCode (Gen.charge P) := by
  intro n X V top ht
  apply (h ht n).mono
  intro D _ hw
  apply (((hw.right one).right one).map (regroup_inj n)).refine (g := rearrange)
  intro i
  constructor
  · rintro ⟨h,i',r,l,a⟩ ⟨h',j,s,t,b⟩ ⟨hh,hi,hr,hl,e⟩
    exact ⟨hl,Prod.ext hh (Prod.ext hi hr),e⟩
  · rintro ⟨h,i',r,l,a⟩ ⟨⟨h',j,s⟩,t,b⟩ ⟨hl,hc,e⟩
    change (h,i',r) = (h',j,s) at hc
    cases hc
    exact ⟨(h,i',r,t,b),⟨rfl,rfl,rfl,hl,e⟩,rfl⟩

theorem finish {B : Pay} (h : BCode B) : LCode (Gen.finish B) := charge h.stage

theorem step (h : SCode P)
    (hu : ∀ ⦃X : Type⦄ ⦃V : (X → ℕ) → Prop⦄, Writes V ctrlRead (fun _ => u)) :
    LCode (Gen.step P u) := by
  have he : Gen.step P u = fun l => (Gen.charge P l).seq (Gen.control u l) := by
    funext l x y
    apply propext
    constructor
    · rintro ⟨e,g⟩
      exact ⟨(x.1,y.2),⟨rfl,g⟩,e,rfl⟩
    · rintro ⟨z,⟨e,g⟩,h,k⟩
      change x.1 = z.1 at e
      change z.2 = y.2 at k
      rw [← e] at h
      rw [k] at g
      exact ⟨h,g⟩
  rw [he]
  exact (charge h).seq (control hu)

end LCode

def dilate (k : ℕ) (x : State) : State := (x.1,Dilation k x.2)

def Realize (P : Action State) (x y : State) :=
  Multiples (fun k => P (dilate k x) (dilate k y))

namespace Realize

variable {P Q : Action State} {x y z : State}

theorem seq (h : Realize P x y) (g : Realize Q y z) : Realize (P.seq Q) x z :=
  (Multiples.and h g).mono fun _ _ e => ⟨_,e.1,e.2⟩

theorem refl (P : Action State) (x : State) : Realize P.star x x :=
  Multiples.all fun _ _ => .refl

theorem head (h : Realize P x y) (g : Realize P.star y z) : Realize P.star x z :=
  (Multiples.and h g).mono fun _ _ e => .head e.1 e.2

theorem step {P : Round} {u : Action Triple} {l : Digits} {a b : Bank} {c d : Triple}
    (h : u c d) (e : Bulk (P c.2.2 l) a b) : Realize (Gen.step P u l) (c,a) (d,b) :=
  Multiples.mono e fun _ _ he => ⟨h,he⟩

theorem control {u : Action Triple} {l : Digits} {a : Bank} {c d : Triple}
    (h : u c d) : Realize (Gen.control u l) (c,a) (d,a) := step h (Bulk.id a)

theorem finish {B : Pay} {l : Digits} {a b : Bank} {c : Triple}
    (h : Bulk (B l) a b) : Realize (Gen.finish B l) (c,a) (c,b) :=
  Multiples.mono h fun _ _ he => ⟨rfl,he⟩

end Realize

def Valid (l : Digits) (h z : ℕ) (a : Bank) :=
  a.OK ∧ 0 ≤ (Prices.flat (price l h z)).slack a

def Tight (l : Digits) (h z : ℕ) (a : Bank) :=
  Balanced (.flat (price l h z)) a ∧ 0 < a.scale

def Parked (a : Bank) := a.m = 0 ∧ a.t = 0 ∧ 0 < a.park

theorem Parked.pos {a : Bank} (h : Parked a) : 0 < a.scale := by
  simpa [Bank.scale,h.1,h.2.1] using h.2.2

def moveIn : Action Triple := keep ⊗ₐ forward.star
def start := step (fun _ _ => gather) moveIn

theorem start_code : LCode start :=
  LCode.step gather_code.stage (fun {_ _} => idle.tensor (take_one.tensor pooled_put).star)

theorem start_sound {l : Digits} {u v : Triple} {a b : Bank} (e : start l (u,a) (v,b))
    (h : Valid l u.1 (argument u) a) :
    u.1 = v.1 ∧ argument u = argument v ∧ Valid l u.1 (argument u) b := by
  obtain ⟨⟨hh,hm⟩,hg⟩ := e
  obtain ⟨n,hn⟩ := star_iff.mp hm
  obtain ⟨h₁,h₂⟩ := (forward_rep ..).mp hn
  obtain ⟨hb,_,he⟩ := (gather_safe _).run hg h.1
  exact ⟨hh,by dsimp only [argument] at *;omega,hb,h.2.trans he⟩

def ready (a : Bank) : Bank := (a.scale,0,0,a.amt)

theorem start_full {l : Digits} {h z : ℕ} {a : Bank} (ha : Tight l h z a) :
    Realize (start l) ((h,z,0),a) ((h,0,z),ready a) ∧ Tight l h z (ready a) := by
  have he : moveIn (h,z,0) (h,0,z) :=
    ⟨rfl,star_iff.mpr ⟨z,(forward_rep ..).mpr (by simp)⟩⟩
  refine ⟨Realize.step he (gather_full ha.1.1),?_,?_⟩
  · refine ⟨⟨ha.2.le,le_rfl,le_rfl,ha.1.1.2.2.2⟩,?_⟩
    simpa [Prices.flat_slack,ready,Bank.scale,Bank.m,Bank.t,Bank.park,Bank.amt] using ha.1.2
  · simpa [ready,Bank.scale,Bank.m,Bank.t,Bank.park] using ha.2

end VASS.Gen
