import Proofs.Upper.ProjectedStack.Before
import Proofs.Upper.FreshSigns.Line

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L V U M p q n : ℕ} {G w u v r c t : List (Arc d)} {x y z : Config d}
  {W : Finset (Fin d)} {A : Chunk d} {a : Arc d} {cs : List (List (Arc d))}

variable {H : Space d} {m : Fin n → Stock d} {J D : Finset (Fin d)}
  {α : Stock d} {E : ℕ}

theorem real_effect (hw : Run G x w y) (i : Fin d) :
    (y.stock i : ℝ) = (x.stock i : ℝ) + (effect w i : ℝ) := by
  exact_mod_cast hw.effect_eq i

theorem Closing.real_error (h : Closing G W x w cs M V) (he : M*V ≤ E) (b : ℕ) (i : Fin d) :
    |beforeSum h.moves b i - (effect (w.take b) i : ℝ)| ≤ E := by
  rw [h.value,abs_sub_comm]
  have ht : |effect (w.take b) i - effect (cs.take b).flatten i| ≤ (E : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (h.error b i).trans he
  exact_mod_cast ht

theorem Closing.stock (h : Closing G A.waiting A.start A.word cs M V)
    (he : M*V ≤ E) (hg : CoversClosed G H) (hr : Run G A.start A.word A.finish) :
    StackStock G H A h.moves E := by
  refine ⟨h.options,?_,h.real_error he,?_,?_⟩
  · intro k
    obtain ⟨y,c,_,hc,hk⟩ := h.options k
    rw [← hk]
    exact ⟨hg _ _ hc.trace,fun i hi => by simp [liftRow,hc.zero i hi]⟩
  · intro i
    have hb := h.real_error he A.word.length i
    rw [List.take_length,before_full _ le_rfl] at hb
    rw [real_effect hr,add_sub_add_left_eq_sub]
    exact hb
  · intro D α ha i hi b
    have hw := hr
    have hx : A.word = A.word.take b ++ A.word.drop b := (List.take_append_drop ..).symm
    rw [hx] at hw
    obtain ⟨y,hy,_⟩ := hw.cut
    linarith [(abs_le.mp (h.real_error he b i)).1,ha i hi,real_effect hy i,
      Nat.cast_nonneg (α := ℝ) (y.stock i)]

theorem stack_budget : ∃ a, ∀ d L U, d ≤ L → storedSize d L U * L ≤ elementary a (L+U) := by
  open Framed in
    let x (p : Data) := p.L+p.B
    have h := elementary_start x
    have hl : Bounds.Within (elementaryFamily x) Data.L := h.lower fun _ => Nat.le_add_right ..
    have hs : Bounds.Within (elementaryFamily x) Data.B := h.lower fun _ => Nat.le_add_left ..
    have hd : Bounds.Within (elementaryFamily x) Data.d := hl.lower Data.h
    have hw := ((Bounds.Within.const 2).mul hs).add (.const 1)
    obtain ⟨b,hb⟩ := (hl.mul (hw.pow hd)).mul hl
    exact ⟨b,fun d L s hd => hb ⟨d,L,s,hd⟩⟩

theorem fresh_stock : FreshStock := by
  obtain ⟨a,ha⟩ := stack_budget
  refine ⟨a,?_⟩
  intro d G H A s h U L hd hl hv hg hc
  obtain ⟨cs,ht⟩ := projected_stack _ _ _ _ _ _ _ _ hc.run hl hv hc.ceiling
  exact ⟨_,ht.stock (ha d L U hd) hg hc.run⟩

end VASS.Ordinary.Raw.Terminal
