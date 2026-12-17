import Proofs.Upper.ResidueStops.Graph

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered

variable {d n k p q r L V h s U B E D S : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J W : Finset (Fin d)} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {j : Check d} {e b : List (Event d)}

namespace Register

open Access
noncomputable section

variable {hd : 0 < D} {g : Digits d D}

theorem digit_step (ha : a ∈ graph G hd) (i : Fin d) :
    ((state d hd a.dst i).val : ℤ) ≡ (state d hd a.src i).val + a.change i [ZMOD (D : ℤ)] := by
  obtain ⟨b,_,g,rfl⟩ := find ha
  simp only [edge,state_pack,shift]
  exact digit_eq hd _

theorem record (hw : Walk (graph G hd) p w q) (i : Fin d) :
    ((state d hd q i).val : ℤ) ≡ (state d hd p i).val + effect w i [ZMOD (D : ℤ)] := by
  induction hw with
  | nil => simp
  | cons ha _ ih =>
    rw [effect_cons,← add_assoc]
    exact ih.trans ((digit_step ha i).add_right _)

theorem difference (hw : Walk (graph G hd) p w q) (hv : Walk (graph G hd) p v q) (i : Fin d) :
    (D : ℤ) ∣ effect v i - effect w i :=
  Int.modEq_iff_dvd.mp ((Int.ModEq.refl _).add_left_cancel
    ((record hw i).symm.trans (record hv i)))

theorem script (h : Script G p e q) : Walk G p (bare e) q := by
  induction h with
  | nil => exact .nil _
  | edge ha _ ih => exact .cons ha ih
  | stop _ ih => exact ih

end
end Register
end VASS.Ordinary.Raw.Terminal
