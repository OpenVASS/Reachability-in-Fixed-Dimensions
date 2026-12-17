import Proofs.Upper.NestedScan.Piece

/-! Each sweep contains at most d parts. Combine their outer choices
in list order, then combine their remaining requests at the common
budget. Both sweeps use the same final peak height. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a f g z M N : ℕ}

open Scales

variable {D : ℕ → ℕ} {F : Journey d} {l : ℕ} {T : Track d l}

def EachLater (G : List (Arc d)) (J : Finset (Fin d)) (t : List (Chunk d))
    (E c r : ℕ) (D R : ℕ → ℕ) (p q k : ℕ) :=
  ∀ C ∈ t, Request d p q k (fun i j => DeferredPart G J C E c r (D i) (R j))

def Parts (G : List (Arc d)) (J : Finset (Fin d)) (t : List (Chunk d)) (E M h : ℕ) :=
  ∀ C ∈ t, Scales.Part G J C E M h

theorem parts_stable : Stable (Parts G J t E) :=
  fun hm hh hp C he => part_stable hm hh (hp C he)

def SweepLater (G : List (Arc d)) (J : Finset (Fin d)) (t : List (Chunk d))
    (E c r M h : ℕ) :=
  NestedWindows d c r (d*(M*M)) M h (Parts G J t E)

theorem sweep_stable : Stable (SweepLater G J t E c r) :=
  fun hm hh hp => NestedWindows.relax hp parts_stable le_rfl
    (Nat.mul_le_mul_left d (Nat.mul_le_mul hm hm)) hm hh

theorem EachLater.sweep (he : EachLater G J t E c r D R p q k)
    (hs : Sweep G s h U W x w y t) (hD : Monotone D) (hR : Monotone R) :
    Request d p q (d*k) (fun i j => SweepLater G J t E c r (D i) (R j)) := by
  have hn := hs.length.trans (show W.card ≤ d by simpa using Finset.card_le_univ W)
  apply (series t (fun C i j => DeferredPart G J C E c r (D i) (R j))
    (fun _ _ => fun hi hj => DeferredPart.stable (hD hi) (hR hj)) he).map (Nat.mul_le_mul_right k hn)
  intro i j hu
  exact (NestedWindows.family t (fun C => Scales.Part G J C E) (fun _ _ => part_stable)
    hu).relax parts_stable le_rfl (Nat.mul_le_mul_right _ hn) le_rfl le_rfl

theorem share_sides (hs : A.Cut F W V (R p) (R q) U) (hD : Monotone D) (hR : Monotone R)
    (hu : EachLater F.graph J A.left E c r D R p q k)
    (hv : EachLater (back F.graph) J A.right E c r D R p q k)
    (hw : p + Scan.width d ((d+d)*k+z) ≤ q) :
    ∃ i j, WindowLeft d p q z i j ∧
      NestedWindows d c r ((d+d)*(D i*D i)) (D i) (R j) (fun M H =>
        Parts F.graph J A.left E M H ∧ Parts (back F.graph) J A.right E M H) := by
  rw [Nat.add_mul] at hw
  have h₁ := hu.sweep hs.left hD hR
  have h₂ := hv.sweep hs.right hD hR
  obtain ⟨i,j,hij,hl,hr⟩ := h₁.pair h₂
    (fun hi hj => sweep_stable (hD hi) (hR hj)) p q z le_rfl le_rfl hw
  refine ⟨i,j,hij,?_⟩
  rw [Nat.add_mul]
  exact NestedWindows.pair hl hr parts_stable

end VASS.Ordinary.Raw.Terminal.Outer
