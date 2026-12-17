import Statements.GroupProduct
import Proofs.Upper.MultiStore.Lower

namespace VASS.Ordinary.Journey
open Linear Linear.Ordered Linear.Grouping

variable {d M E B Q : ℕ} {W : Journey d} {f : Row d} {H K : Space d}
    {G G' w : List (Arc d)} {p : ℕ}

variable {r : Representatives d} {q : ℕ} {x y : Config d}

theorem Levels.walk (h : Levels G H r E) (hw : Walk G p w q) :
    Transmit H (r p) (r q) (effect w) := by
  unfold Transmit
  induction hw with
  | nil p =>
    have he : liftRow (effect ([] : List (Arc d))) = 0 := by funext i;simp [liftRow]
    rw [he,add_zero,sub_self]
    exact H.zero_mem
  | @cons a w q ha _ ih =>
    have he : liftRow (effect (a :: w)) = liftRow a.change + liftRow (effect w) := by
      funext i;simp [liftRow]
    rw [he]
    convert H.add_mem (h.edges a ha) ih using 1
    abel

theorem run_change (hw : Run G x w y) :
    liftMark y.stock = liftMark x.stock + liftRow (effect w) := by
  funext i
  simp only [liftMark,Pi.add_apply,liftRow]
  exact_mod_cast hw.effect_eq i

theorem Levels.run (h : Levels G H r E) (he : liftMark x.stock - r x.pc ∈ H)
    (hw : Run G x w y) : liftMark y.stock - r y.pc ∈ H := by
  rw [run_change hw]
  convert H.add_mem he (h.walk hw.walk) using 1
  abel

theorem Levels.effects (h : Levels G H r E) : Journey.effects G ⊆ H := by
  rintro _ ⟨u,⟨⟨p,hw⟩,_⟩,rfl⟩
  simpa [Transmit] using h.walk hw

theorem Rated.priced (h : W.Rated H r f E B) : W.Priced H f E B := by
  refine ⟨h.run,?_,h.levels.effects,h.size,h.sign,h.box⟩
  exact fun u v y _ hr => ⟨r y.pc,h.levels.bounded _,h.levels.run h.entry hr⟩

end VASS.Ordinary.Journey
