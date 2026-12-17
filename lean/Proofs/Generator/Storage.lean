import Proofs.Generator.Trees
import Mathlib.Data.Fintype.Sum

/-!
Physical storage for digits. The top digit is an index in the printer.
All smaller digits except h are stored as freely split pairs. The
readable argument r will be represented by one more such pair.
-/

namespace VASS.Gen

open Action

variable {A B X : Type} {V : (X → ℕ) → Prop}

/-- Dispatch on the unchanged first component. -/
def fibre (p : A → Action B) : Action (A × B) :=
  fun x y => x.1 = y.1 ∧ p x.1 x.2 y.2

namespace fibre

theorem seq (p q : A → Action B) :
    (fibre p).seq (fibre q) = fibre (fun i => (p i).seq (q i)) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨z,⟨he,h⟩,he',h'⟩
    rw [← he] at h'
    exact ⟨he.trans he',_,h,h'⟩
  · rintro ⟨he,z,h,h'⟩
    exact ⟨(x.1,z),⟨rfl,h⟩,he,h'⟩

theorem alt (p q : A → Action B) :
    (fibre p).alt (fibre q) = fibre (fun i => (p i).alt (q i)) := by
  funext x y
  exact propext and_or_left.symm

theorem rep (p : A → Action B) (n : ℕ) :
    (fibre p).rep n = fibre (fun i => (p i).rep n) := by
  induction n with
  | zero =>
    funext x y
    exact propext Prod.ext_iff
  | succ n ih =>
    rw [Action.rep,ih,seq]
    rfl

theorem star (p : A → Action B) :
    (fibre p).star = fibre (fun i => (p i).star) := by
  funext x y
  simp only [star_iff,rep,fibre,exists_and_left]

theorem bounded (p : A → Action B) (n : ℕ) :
    (fibre p).bounded n = fibre (fun i => (p i).bounded n) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨j,hj,h⟩
    rw [rep] at h
    exact ⟨h.1,j,hj,h.2⟩
  · rintro ⟨he,j,hj,h⟩
    exact ⟨j,hj,by rw [rep];exact ⟨he,h⟩⟩

end fibre

abbrev Mem := Digits × Bank
abbrev PairLoc := Unit ⊕ Unit

def Sites : ℕ → Type
  | 0 => BLoc
  | n+1 => PairLoc ⊕ Sites n

def sitesFinite : (n : ℕ) → Fintype (Sites n)
  | 0 => inferInstanceAs (Fintype BLoc)
  | n+1 =>
    letI := sitesFinite n
    inferInstanceAs (Fintype (PairLoc ⊕ Sites n))

instance (n : ℕ) : Fintype (Sites n) := sitesFinite n

theorem sites_card (n : ℕ) : Fintype.card (Sites n) = 2*n + 4 := by
  induction n with
  | zero =>
    change Fintype.card BLoc = _
    simp [BLoc]
  | succ n ih =>
    change Fintype.card (PairLoc ⊕ Sites n) = _
    rw [Fintype.card_sum,ih]
    simp [PairLoc];omega

def attach (v : ℕ × Mem) : Mem := (v.1 :: v.2.1, v.2.2)

def load : (n D : ℕ) → Vec (Sites n) → Mem
  | 0,D => fun v => ([],bankRead D v)
  | n+1,D => attach ∘ pairRead pooled (load n D)

theorem load_length (n D : ℕ) (x : Vec (Sites n)) : (load n D x).1.length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change List.length (_ :: (load n D (x ∘ Sum.inr)).1) = _
    rw [List.length_cons,ih]

theorem load_ok (n D : ℕ) (x : Vec (Sites n)) : Bank.OK (load n D x).2 := by
  induction n with
  | zero => exact bankRead_ok _ _
  | succ n ih => exact ih (x ∘ Sum.inr)

variable {n D : ℕ}

theorem store_zero {p : X → Action Bank} {q : X → Digits → Action Bank}
    (h : Writes V (bankRead D) p) (e : ∀ i, p i = q i []) :
    Writes V (load 0 D) (fun i => fibre (q i)) := by
  apply h.refine (g := fun a => ([],a))
  intro i
  rw [e]
  refine ⟨fun _ _ h => ⟨rfl,h⟩,?_⟩
  rintro a ⟨l,b⟩ ⟨hl,hb⟩
  exact ⟨b,hb,Prod.ext hl rfl⟩

theorem store_succ {p : X → ℕ → Digits → Action Bank} {q : X → Digits → Action Bank}
    (h : Writes V (pairRead pooled (load n D)) (fun i => fibre (fun x => fibre (p i x))))
    (e : ∀ i x l, p i x l = q i (x::l)) :
    Writes V (load (n+1) D) (fun i => fibre (q i)) := by
  apply h.refine (g := attach)
  intro i
  constructor
  · rintro ⟨x,l,a⟩ ⟨y,s,b⟩ ⟨hx,hl,hb⟩
    exact ⟨congrArg₂ List.cons hx hl,(e i x l) ▸ hb⟩
  · rintro ⟨x,l,a⟩ ⟨s,b⟩ ⟨hs,hb⟩
    change x::l = s at hs
    subst s
    exact ⟨(x,l,b),⟨rfl,rfl,by rw [e];exact hb⟩,rfl⟩

theorem read_head {p : X → Digits → Action Bank}
    (h : Writes V (load n D) (fun i => fibre (p i))) :
    Writes V (pairRead pooled (load n D))
      (fun i => fibre (fun x => fibre (fun l => (p i l).bounded x))) := by
  apply (bounded_read h).congr
  intro i a b
  simp only [fibre.bounded]
  rfl

theorem store_all {p : X → Action Bank} (h : Writes V (bankRead D) p) (n : ℕ) :
    Writes V (load n D) (fun i => fibre (fun _ => p i)) := by
  induction n with
  | zero => exact store_zero h fun _ => rfl
  | succ n ih =>
    apply store_succ (p := fun i _ _ => p i) _ (fun _ _ _ => rfl)
    exact ih.right _

theorem tree_code (f : Tariff) (n b : ℕ) {top : X → ℕ} (htop : Arithmetic V top) :
    Multiples (fun D => Writes V (load n D) (fun i =>
      fibre (fun l => tree f (l ++ [top i]) b))) := by
  induction n generalizing b with
  | zero =>
    apply ((write_flow (V := V) (f.eff 1 1)).and (write_flow (V := V) (f.eff 0 1))).mono
    rintro D _ ⟨a,c⟩
    apply store_zero (a.seq ((c.copies (.const b)).seq (c.bounded htop)))
    intro i
    rfl
  | succ n ih =>
    apply ((ih 0).and (ih 1)).mono
    rintro D _ ⟨a,c⟩
    let p (i : X) (x : ℕ) (l : Digits) := tree f (x :: (l ++ [top i])) b
    apply store_succ (p := p) _ (fun _ _ _ => rfl)
    have h := (a.right pooled).seq (((c.copies (.const b)).right pooled).seq (read_head c))
    apply h.congr
    intro i s t
    change ((fibre (fun _ : ℕ => fibre (fun l => tree f (l ++ [top i]) 0))).seq
      ((fibre (fun _ : ℕ => (fibre (fun l => tree f (l ++ [top i]) 1)).rep b)).seq
        (fibre (fun x => fibre (fun l => (tree f (l ++ [top i]) 1).bounded x))))) s t ↔ _
    simp only [fibre.rep,fibre.seq]
    rfl

end VASS.Gen
