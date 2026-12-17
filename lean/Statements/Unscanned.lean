import Statements.IntervalRun
import Statements.Raw
import Statements.ResidualAccess

/-! ST §2.2. At an unscanned slot, the private variable multiplies
a short gain word. The access word is independent of this variable
and does not appear in the homogeneous equation. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

variable {d l r D S P R W T Q H K C p q : ℕ} {G w u v : List (Arc d)}
    {J U : Finset (Fin d)} {x y a b : Stocking d} {s t : List (Stage d)}
    {A : Spine d l r} {c : ℕ → Row d} {z : Fin (l+1) → Stocking d}
variable {m n : ℕ} {o j : Stocking d} {E : End d}

structure FixedEnd (G : List (Arc d)) (J : Finset (Fin d)) (D S Q T p : ℕ)
    (x z : Stocking d) (E : End d) (a : Stocking d) (n : ℕ) : Prop where
  prepared : Prepared G J p S E
  neutral : Access.Neutral D E.access
  paid : Legal J (fun i => x i) E.access
  first : Legal E.small (fun i => (x i : ℤ) + effect E.access i) E.gain
  marks : ∀ i ∈ J, i ∉ E.small → 1 ≤ a i
  base : ∀ i, ((x i : ℤ) - (T : ℤ)*a i).natAbs ≤ Q
  inner : ∀ i, (z i : ℤ) = a i + (D : ℤ)*n*effect E.gain i
  count : n ≤ S

def FixedRule : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (J : Finset (Fin d)) (P R W S Q T D p : ℕ)
    (x z : Stocking d) (E : End d) (a : Stocking d) (n : ℕ),
    Scale P R W S Q T → D ≤ S → BoundUpdates G S →
    FixedEnd G J D S Q T p x z E a n → (∀ i ∈ J, 1 ≤ z i) →
    (∀ w, Walk G p w p → Legal (univ \ J) (fun i => x i) w) →
    ∃ w y, Run G ⟨p,x⟩ w ⟨p,y⟩ ∧ w.length ≤ T*S^4 ∧ Near T S Q y z ∧
      ∀ i, (D : ℤ) ∣ effect w i

def Unscanned : Prop :=
  ∀ {d l r : ℕ} {X Y : Type} [Fintype X] (G : List (Arc d)) (A : Spine d l r)
    (V : Visits X Empty Y d l r) (D P R W S T Q : ℕ) (h v : X → ℕ)
    (n : Fin l → Fin r → ℕ) (z : Fin (l+1) → Stocking d) (x y : Stocking d)
    (E F : End d) (a b : Stocking d) (j k : ℕ) (c : ℕ → Row d),
    Scale P R W S Q T → A.Valid G V.active S → A.Basis D → A.Potential G c →
    (∀ k j i, V.column k j i = (D : ℤ)*effect (A.cycle k j) i) →
    Inner V h v T S Q n z →
    A.Exterior V.active c D (A.node 0) (A.node (Fin.last l)) x y [] [] →
    FixedEnd G V.active D S Q T (A.node 0) x (z 0) E a j →
    FixedEnd (back G) V.active D S Q T (A.node (Fin.last l)) y (z (Fin.last l)) F b k →
    ∃ w, Run G ⟨A.node 0,x⟩ w ⟨A.node (Fin.last l),y⟩ ∧ w.length ≤ T*S^9

end VASS.Ordinary.Raw.Terminal
