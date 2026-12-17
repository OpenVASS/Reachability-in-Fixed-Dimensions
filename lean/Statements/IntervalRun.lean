import Statements.Side
import Statements.DeepSplit

/-! A terminal interval of CT. The right side starts from the
exterior exit in reverse. A potential on controls gives the levels
modulo the cycle space, and ordinary scalar floors on inactive rows.
All compatibility and residue conditions are on exterior ports. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

variable {d l r D S P R W T Q H K C p q : ℕ} {G w u v : List (Arc d)}
    {J U : Finset (Fin d)} {x y a b : Stocking d} {s t : List (Stage d)}
    {A : Spine d l r} {c : ℕ → Row d} {z : Fin (l+1) → Stocking d}

namespace Spine

def Potential (A : Spine d l r) (G : List (Arc d)) (c : ℕ → Row d) :=
  ∀ e ∈ G, InSpace A.matrix (fun i => e.change i - (c e.dst i - c e.src i))

def Floor (J : Finset (Fin d)) (c : ℕ → Row d) (p : ℕ) (x : Stocking d) :=
  ∀ q i, i ∉ J → 0 ≤ (x i : ℤ) + (c q i - c p i)

structure Exterior (A : Spine d l r) (J : Finset (Fin d)) (c : ℕ → Row d)
    (D p q : ℕ) (x y : Stocking d) (s t : List (Stage d)) : Prop where
  floor : Floor J c p x
  level : InSpace A.matrix (fun i => (y i : ℤ) - x i - (c q i - c p i))
  mod : ∀ i, (D : ℤ) ∣ (y i : ℤ) - x i -
    (Stage.original s i + (∑ k, effect (A.path k) i) - Stage.original t i)

end Spine

structure Oriented {X : Type} (G : List (Arc d)) (J : Finset (Fin d)) (h : X → ℕ)
    (S Q T W C D p q : ℕ) (x z : Stocking d) (s : List (Stage d)) : Prop where
  length : s.length ≤ S
  entry : ∃ (U : Finset (Fin d)) (a : Stocking d),
    Scanned G J h S Q T W C D p q U (fun i => x i) (fun i => a i) s ∧
    (∀ i, ((x i : ℤ) - (T : ℤ)*a i).natAbs ≤ Q) ∧
    ∀ i, (z i : ℤ) = a i + Stage.total s i

def IntervalRun : Prop :=
  ∀ {d l r : ℕ} {X Y : Type} [Fintype X] (G : List (Arc d)) (A : Spine d l r)
    (V : Visits X Empty Y d l r) (D P R W C S T Q p q : ℕ) (h v : X → ℕ)
    (n : Fin l → Fin r → ℕ) (z : Fin (l+1) → Stocking d) (x y : Stocking d)
    (s t : List (Stage d)) (c : ℕ → Row d),
    Scale P R W S Q T → W ≤ C → (∑ i, h i) ≤ S →
    A.Valid G V.active S → A.Basis D → A.Potential G c →
    (∀ k j i, V.column k j i = (D : ℤ)*effect (A.cycle k j) i) →
    Inner V h v T S Q n z → A.Exterior V.active c D p q x y s t →
    Oriented G V.active h S Q T W C D p (A.node 0) x (z 0) s →
    Oriented (back G) V.active h S Q T W C D q (A.node (Fin.last l)) y (z (Fin.last l)) t →
    ∃ w, Run G ⟨p,x⟩ w ⟨q,y⟩ ∧ w.length ≤ T*S^145

end VASS.Ordinary.Raw.Terminal
