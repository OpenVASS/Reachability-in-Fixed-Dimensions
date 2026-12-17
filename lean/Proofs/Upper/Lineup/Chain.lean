import Statements.Lineup
import Proofs.Upper.Joint.Model

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered

noncomputable section

variable {d h l r c M N P R W S Q T D : ℕ}

namespace Lineup

variable {L : Lineup d h}

theorem first (g : Fin (h+1) → Chain d) (p : Fin h → Journey d) :
    (interleave h g p).first = (g 0).first := by cases h <;> rfl

theorem last (g : Fin (h+1) → Chain d) (p : Fin h → Journey d) :
    (interleave h g p).last = (g (Fin.last h)).last := by
  induction h with
  | zero => rfl
  | succ h ih => exact ih (g ∘ Fin.succ) (p ∘ Fin.succ)

theorem exec {g : Fin (h+1) → Chain d} {p : Fin h → Journey d} (a b : Fin (h+1) → Stocking d)
    (hg : ∀ j, (g j).Exec (a j) (b j) (N*M))
    (hp : ∀ i, Connects (p i) (b i.castSucc) (a i.succ) (T*S^145)) :
    (interleave h g p).Exec (a 0) (b (Fin.last h)) (lengthBound h M N S T) := by
  induction h with
  | zero =>
    apply (hg 0).weaken
    simp [lengthBound]
  | succ h ih =>
    have ht := ih (g := g ∘ Fin.succ) (p := p ∘ Fin.succ)
      (a ∘ Fin.succ) (b ∘ Fin.succ) (fun j => hg j.succ) (fun i => hp i.succ)
    refine ⟨_,_,_,hg 0,⟨_,_,_,hp 0,ht,le_rfl⟩,?_⟩
    rw [lengthBound,lengthBound,Nat.mul_succ _ (h+1)]
    omega

theorem size (g : Fin (h+1) → Chain d) (p : Fin h → Journey d) :
    (interleave h g p).size = (∑ j, (g j).size) + h := by
  induction h with
  | zero => simp [interleave]
  | succ h ih =>
    rw [interleave,Chain.size,Chain.size,Chain.size,ih,Fin.sum_univ_succ (fun j => (g j).size)]
    simp only [Function.comp_apply]
    omega

end Lineup
end
end VASS.Ordinary.Raw.Terminal
