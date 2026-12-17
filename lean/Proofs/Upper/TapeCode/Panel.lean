import Proofs.Upper.TapeCode.Forms

namespace VASS.Ordinary.Raw.Reward.Layers.Tape

open Journey Finset
variable {d p q n b t r L H M N K T W : ℕ} {G E w u : List (Arc d)}
    {x y : Config d} {π : Price d} {i j k l : Fin d} {σ : ℤ} {C : Chart d}
    {A : Tape d} {F : Frame} {m : ℕ → ℕ} {v : Key → ℕ}
    {X Y : Stocking d} {P : Packet}

open Classical in
noncomputable def guards (G : List (Arc d)) (π : Price d) (i j : Fin d)
    (p q n L : ℕ) (x : Config d) (F : Frame) (l : Fin d) : Affine × Affine :=
  if l = i then (startForm F p,constant 0)
  else if l = j then (otherForm F q,constant 0)
  else if ActiveAt G π l then (cushion n L p q,cushion n L p q)
  else (constant (min (strip n L) (x.stock l)),constant 0)

noncomputable def panel (A : Tape d) (G : List (Arc d)) (π : Price d) (i j : Fin d)
    (p q L : ℕ) (x : Config d) (F : Frame) : Panel d where
  move := A.travel F
  entry l := (guards G π i j p q A.length L x F l).1
  exit l := (guards G π i j p q A.length L x F l).2

theorem accepts (h : A.Admits G π i j p q L x F X Y v) :
    (A.panel G π i j p q L x F).Accepts X Y v := by
  intro l
  simp only [panel,travel_val,h.1,and_true]
  by_cases hi : l = i
  · subst l
    simp only [guards,if_true,start_val,constant_val]
    have := h.2.1
    omega
  by_cases hj : l = j
  · subst l
    simp only [guards,if_neg hi,if_true,other_val,constant_val]
    have := h.2.2.1
    omega
  by_cases ha : ActiveAt G π l
  · simp only [guards,if_neg hi,if_neg hj,if_pos ha,cushion_val]
    have := (h.2.2.2 l hi hj).1 ha
    omega
  · simp only [guards,if_neg hi,if_neg hj,if_neg ha,constant_val]
    have := (h.2.2.2 l hi hj).2 ha
    omega

theorem admits (hij : i ≠ j)
    (h : (A.panel G π i j p q L x F).Accepts X Y v) :
    A.Admits G π i j p q L x F X Y v := by
  refine ⟨fun l => (travel_val ..).symm.trans (h l).2.2,?_,?_,?_⟩
  · have hh := (h i).1
    simpa [panel,guards,start_val] using hh
  · have hh := (h j).1
    simpa [panel,guards,hij.symm,other_val] using hh
  · intro l hi hj
    have h₁ := (h l).1
    have h₂ := (h l).2.1
    constructor
    · intro ha
      simp only [panel,guards,if_neg hi,if_neg hj,if_pos ha,cushion_val] at h₁ h₂
      omega
    · intro ha
      simpa [panel,guards,hi,hj,ha] using h₁

end VASS.Ordinary.Raw.Reward.Layers.Tape
