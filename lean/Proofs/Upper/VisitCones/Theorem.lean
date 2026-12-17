import Proofs.Upper.VisitCones.Letter

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {J : Journey d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}
variable {n j : ℕ} {m₀ m₁ m₂ m₃ : List (Stock d)} {α₀ v₀ v₁ : Stock d}


theorem Letter.card (d L : ℕ) : Fintype.card (Letter d L) = 2^((2*columnBound d L+1)^d) := by
  unfold Letter
  rw [Fintype.card_finset,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

theorem Letter.bound {I : Type} {F : Bounds.Family I} {D P : I → ℕ}
    (hd : Bounds.Within F D) (hp : Bounds.Within F P) :
    Bounds.Within F (fun x => Fintype.card (Letter (D x) (P x)) + P x +
      visitCap (D x) (P x) (P x)) := by
  have hb := (Placed.chunkBound hd (hp.mul hp)).mul hp
  have hv := hb.add (hp.mul (((Bounds.Within.const 2).mul hp).add (.const 1)))
  have hc := (((Bounds.Within.const 2).mul (hb.mul hp)).add (.const 1)).pow hd
  simp only [Letter.card]
  exact (((Bounds.Within.const 2).pow hc).add hp).add hv

theorem visit_cones : VisitCones := by
  let x (p : ℕ × ℕ) := p.1 + p.2
  have hx := elementary_start x
  have hd : Bounds.Within (elementaryFamily x) Prod.fst := hx.lower fun _ => Nat.le_add_right ..
  have hl : Bounds.Within (elementaryFamily x) Prod.snd := hx.lower fun _ => Nat.le_add_left ..
  obtain ⟨c,hc⟩ := Letter.bound hd hl
  exact ⟨c,fun d L => ⟨Letter.card d L,hc (d,L),fun _ _ W hj h₁ h₂ =>
    Letter.exists_letter hj h₁ h₂ W⟩⟩

end VASS.Ordinary.Raw.Terminal
