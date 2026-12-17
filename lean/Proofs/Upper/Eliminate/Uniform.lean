import Proofs.Upper.Box.Capacity
import Proofs.Upper.Eliminate.Size
import Proofs.Upper.Padding

/-! Uniform binary size after deleting one elementary-bounded counter. -/

namespace VASS

open Bounds

theorem Bounds.Within.iterate {X : Type} {B : Family X} {f : X → ℕ} (h : Within B f)
    (c : ℕ) : Within B (fun x => (F 2)^[c] (f x)) := by
  induction c with
  | zero => exact h
  | succ c ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨a+1,fun x => ?_⟩
    dsimp only
    rw [Function.iterate_succ_apply']
    exact (F_mono _ (ha x)).trans (B.grow _ _)

theorem Bounds.Within.elementary {X : Type} {B : Family X} {f : X → ℕ} (h : Within B f)
    (c : ℕ) : Within B (fun x => Ordinary.elementary c (f x)) :=
  (h.add (.const c)).iterate c

namespace Ordinary.Eliminate

theorem size_uniform (c : ℕ) :
    ∃ b, ∀ s, (2*elementary c s+1)*(s+2*(s+1)*((elementary c s).size+1)) ≤
      elementary b s := by
  have hs := Price.basic
  have hc := hs.elementary c
  have ht : Within Price.family (fun s => (elementary c s).size) :=
    hc.lower fun s => Nat.size_le.mpr (pow_two_ge _)
  exact (((Within.const 2).mul hc).add (.const 1)).mul
    (hs.add (((Within.const 2).mul (hs.add (.const 1))).mul (ht.add (.const 1))))

theorem size_cutoff (c : ℕ) :
    ∃ b, ∀ {d : ℕ} (A : Instance (d+1)) (i : Fin (d+1)),
      A.source.stock i ≤ elementary c A.size → A.target.stock i ≤ elementary c A.size →
      (remove i (elementary c A.size) A).size ≤ elementary b A.size := by
  obtain ⟨b,hb⟩ := size_uniform c
  refine ⟨b,?_⟩
  intro d A i hx hy
  apply le_trans (size_le ..)
  apply le_trans (Store.instance_size A _ _)
  · apply le_trans _ (hb A.size)
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 2 (Nat.succ_le_succ A.count_le))) _)
  · simpa [Linear.read,unit,ite_mul] using hx
  · simpa [Linear.read,unit,ite_mul] using hy

end Ordinary.Eliminate
end VASS
