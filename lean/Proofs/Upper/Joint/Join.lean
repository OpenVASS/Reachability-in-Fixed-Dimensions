import Proofs.Upper.Joint.Model

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

namespace Model

variable (M N : Model d) [DecidableEq M.X] [DecidableEq N.X]

def glue : M.R ⊕ N.R ⊕ Fin d → M.X ⊕ N.X → ℤ
  | .inl j => Sum.elim (M.row j) 0
  | .inr (.inl j) => Sum.elim 0 (N.row j)
  | .inr (.inr i) => Sum.elim (one (M.right i)) (-one (N.left i))

def combined : Model d where
  X := M.X ⊕ N.X
  R := M.R ⊕ N.R ⊕ Fin d
  finX := inferInstance
  finR := inferInstance
  row := M.glue N
  old := Sum.elim M.old N.old
  left i := .inl (M.left i)
  right i := .inr (N.right i)

theorem in_left (j : M.R) (v : M.X ⊕ N.X → ℕ) :
    Linear.read (M.glue N (.inl j)) v = Linear.read (M.row j) (v ∘ Sum.inl) := by
  rw [glue,read_pair,read_nil,add_zero]

theorem in_right (j : N.R) (v : M.X ⊕ N.X → ℕ) :
    Linear.read (M.glue N (.inr (.inl j))) v = Linear.read (N.row j) (v ∘ Sum.inr) := by
  rw [glue,read_pair,read_nil,zero_add]

theorem between (i : Fin d) (v : M.X ⊕ N.X → ℕ) :
    Linear.read (M.glue N (.inr (.inr i))) v =
      (M.output (v ∘ Sum.inl) i : ℤ) - N.input (v ∘ Sum.inr) i := by
  rw [glue,read_pair,read_neg,read_one,read_one,sub_eq_add_neg];rfl

variable {M N}

theorem tied (h : M.Valid s B T) (g : N.Valid r B T) (he : s.last = r.first) (i : Fin d) :
    Linear.read (M.glue N (.inr (.inr i))) (Sum.elim M.old N.old) = 0 := by
  rw [between]
  change (M.output M.old i : ℤ) - N.input N.old i = 0
  rw [h.finish,g.start,he,sub_self]

theorem combine (h : M.Valid s B T) (g : N.Valid r B T) (he : s.last = r.first)
    (hb : 0 < B) : (M.combined N).Valid (s.join r) B T := by
  refine ⟨?_,?_,?_,?_,h.start,g.finish,?_⟩
  · change Fintype.card (M.X ⊕ N.X) ≤ _
    rw [Fintype.card_sum,size,mul_add]
    exact Nat.add_le_add h.cols g.cols
  · change Fintype.card (M.R ⊕ N.R ⊕ Fin d) + d ≤ _
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,size,mul_add]
    have := h.rows
    have := g.rows
    omega
  · change Fits B (M.glue N)
    rintro (j|j|i) (a|b)
    · exact h.coeff j a
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact g.coeff j b
    · exact one_fits _ _ hb
    · simp only [glue,Sum.elim_inr,Pi.neg_apply,Int.natAbs_neg]
      exact one_fits _ _ hb
  · change SmallReadings B (M.glue N) (Sum.elim M.old N.old)
    rintro (j|j|i)
    · rw [in_left];exact h.rhs _
    · rw [in_right];exact g.rhs _
    · rw [tied h g he];exact Nat.zero_le _
  · intro v t ht hs hv hm
    change ∀ j, Linear.read (M.glue N j) v = Linear.read (M.glue N j) (Sum.elim M.old N.old) at hs
    have h₁ : M.Same (v ∘ Sum.inl) := by
      intro j
      have e := hs (.inl j)
      rw [in_left,in_left] at e
      exact e
    have h₂ : N.Same (v ∘ Sum.inr) := by
      intro j
      have e := hs (.inr (.inl j))
      rw [in_right,in_right] at e
      exact e
    have hm' : M.output (v ∘ Sum.inl) = N.input (v ∘ Sum.inr) := by
      funext i
      have e := hs (.inr (.inr i))
      rw [tied h g he,between] at e
      exact Int.ofNat_inj.mp (sub_eq_zero.mp e)
    have hl := h.restore _ t ht h₁ (fun i => hv (.inl i)) (fun i => hm (.inl i))
    have hr := g.restore _ t ht h₂ (fun i => hv (.inr i)) (fun i => hm (.inr i))
    rw [hm'] at hl
    exact ⟨_,_,_,hl,hr,by rw [size,mul_add]⟩

end Model
end VASS.Ordinary.Raw.Chain
