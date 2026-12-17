import Statements.TapeFit

/-! Local displacement and two guard rows per counter. All eight
multiplicities can be shared between unrelated rows. -/

namespace VASS.Ordinary.Raw.Reward.Layers

open Chain Journey

variable {d : ℕ}

structure Affine where
  cost : ℤ
  weights : Key → ℤ

def Affine.val (f : Affine) (v : Key → ℕ) := f.cost + Linear.read f.weights v

def Affine.Small (f : Affine) (B : ℕ) :=
  f.cost.natAbs ≤ B ∧ ∀ k, (f.weights k).natAbs ≤ B

structure Panel (d : ℕ) where
  move : Fin d → Affine
  entry : Fin d → Affine
  exit : Fin d → Affine

def Panel.Small (P : Panel d) (B : ℕ) :=
  ∀ i, (P.move i).Small B ∧ (P.entry i).Small B ∧ (P.exit i).Small B

def Panel.Accepts (P : Panel d) (X Y : Stocking d) (v : Key → ℕ) :=
  ∀ i, (P.entry i).val v ≤ X i ∧ (P.exit i).val v ≤ Y i ∧
    (X i : ℤ) + (P.move i).val v = Y i

def PanelRule : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (x y : Config d) (P : Panel d) (z : Key → ℕ)
    (N R : ℕ), d+8 ≤ N → P.Small (2^N) → P.Accepts x.stock y.stock z →
    (∀ X Y v, P.Accepts X Y v → ∃ w, Run G (atStock x X) w (atStock y Y)) →
    Compact G x y N R

namespace Tape

def sizeLimit (n L p q : ℕ) :=
  keep n L p q + rate L + strip n L + p+q + fixedSize n L p q

def Coding : Prop :=
  ∀ {d : ℕ} (A : Tape d) (G : List (Arc d)) (π : Price d) (i j k : Fin d) (σ : ℤ)
    (p q L : ℕ) (x y : Config d) (w : List (Arc d)) (C : Chart d) (N R : ℕ),
    i ≠ j → 0 < p → p ≤ L → 0 < q → q ≤ L → σ.natAbs = 1 →
    A.Valid G π i j p q L x y → Run G x w y → C.Valid G π i k L →
    ¬Repeatable (unpaid π G) i k σ →
    let S := x.stock i+x.stock j
    ((large A.length L p q + S*L : ℕ) : ℤ) < gain k σ w →
    Reserves ⟨G,w,x,y⟩ π i j (keep A.length L p q + rate L*S) →
    d+8 ≤ N → sizeLimit A.length L p q ≤ 2^N → Compact G x y N R

end Tape
end VASS.Ordinary.Raw.Reward.Layers
