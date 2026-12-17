import Statements.Unscanned
import Proofs.Upper.Side.Interval
import Proofs.Upper.Mixed.Repeat
import Proofs.Upper.Return.Short

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

variable {d l r D S P R W T Q H K C p q : ℕ} {G w u v : List (Arc d)}
    {J U : Finset (Fin d)} {x y a b : Stocking d} {s t : List (Stage d)}
    {A : Spine d l r} {c : ℕ → Row d} {z : Fin (l+1) → Stocking d}
variable {m n : ℕ} {o j : Stocking d} {E : End d}

def repeats (E : End d) (D T n : ℕ) := copies E.gain (D*(T*n))

def fixedWord (E : End d) (D T n : ℕ) := E.access ++ repeats E D T n

namespace FixedEnd

theorem walk (h : FixedEnd G J D S Q T p x o E a n) : Walk G p (fixedWord E D T n) p :=
  h.prepared.access.append (h.prepared.gain.copies _)

theorem length (h : FixedEnd G J D S Q T p x o E a n)
    (hs : Scale P R W S Q T) (hd : D ≤ S) : (fixedWord E D T n).length ≤ T*S^4 := by
  rw [fixedWord,repeats,List.length_append,copies_length]
  apply le_trans _ (hs.charge (show 3 < 4 by decide) T)
  refine Nat.add_le_add (h.prepared.first.trans ?_) ?_
  · exact ((pow_one S).ge.trans (hs.s_pow (by decide))).trans
      (Nat.le_mul_of_pos_left _ (hs.qpos.trans_le hs.q_le))
  · exact (Nat.mul_le_mul (Nat.mul_le_mul hd (Nat.mul_le_mul_left _ h.count))
      h.prepared.second).trans (le_of_eq (by ring))

theorem residue (h : FixedEnd G J D S Q T p x o E a n) (i : Fin d) :
    (D : ℤ) ∣ effect (fixedWord E D T n) i := by
  rw [fixedWord,repeats,effect_append,effect_copies,Nat.cast_mul]
  exact dvd_add (Int.modEq_zero_iff_dvd.mp (h.neutral i))
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _)

theorem final (h : FixedEnd G J D S Q T p x o E a n) (i : Fin d) :
    (T : ℤ)*o i = (T : ℤ)*a i + effect (repeats E D T n) i := by
  rw [h.inner,repeats,effect_copies]
  push_cast
  ring

theorem short (h : FixedEnd G J D S Q T p x o E a n) (hv : BoundUpdates G S) (i : Fin d) :
    (effect E.access i).natAbs ≤ S*S :=
  (effect_bound h.prepared.access.subset i S (fun _ e => hv _ e i)).trans
    (Nat.mul_le_mul_right _ h.prepared.first)

theorem legal (h : FixedEnd G J D S Q T p x o E a n)
    (hs : Scale P R W S Q T) (hv : BoundUpdates G S)
    (ho : ∀ i ∈ J, 1 ≤ o i) : Legal J (fun i => x i) (fixedWord E D T n) := by
  apply h.paid.append
  intro u v e i hi
  rw [Pi.add_apply]
  by_cases hm : i ∈ E.small
  · exact (h.first.copies (fun j hj => (show (0 : ℤ) ≤ 1 by decide).trans
      (h.prepared.grows j hj)) (D*(T*n))) u v e i hm
  · have h₁ : (T : ℤ) ≤ (T : ℤ)*a i := by
      exact_mod_cast Nat.le_mul_of_pos_right T (h.marks i hi hm)
    have h₂ : (T : ℤ) ≤ (T : ℤ)*o i := by
      exact_mod_cast Nat.le_mul_of_pos_right T (ho i hi)
    have h₃ := h.base i
    have h₄ := h.short hv i
    have h₅ := (Exchange.copies_range h.prepared.gain.subset h.prepared.second hv e i).1
    have h₆ := h.final i
    have h₇ : S*S ≤ Q := (sq S).ge.trans (hs.q_large (by decide))
    have h₈ := hs.absorb (show 1 < 40 by decide)
    have h₉ := hs.charge (show 0 < 1 by decide) Q
    rw [pow_zero,mul_one] at h₉
    unfold repeats at h₆
    omega

end FixedEnd

theorem fixed_rule : FixedRule := by
  intro d G J P R W S Q T D p x z E a n hs hd hv h ho hf
  have hg : Legal univ (fun i => x i) (fixedWord E D T n) := by
    intro u v e i hi
    by_cases hm : i ∈ J
    · exact h.legal hs hv ho u v e _ hm
    · exact hf _ h.walk u v e _ (mem_sdiff.mpr ⟨hi,hm⟩)
  obtain ⟨⟨p',y⟩,hr,hp⟩ := Travel.execute h.walk (z := ⟨p,x⟩) rfl hg
  change p' = p at hp
  subst p'
  refine ⟨_,y,hr,h.length hs hd,fun i => ?_,h.residue⟩
  have he : (y i : ℤ) = x i + effect (fixedWord E D T n) i := hr.effect_eq i
  rw [he,fixedWord,effect_append,h.final]
  have := h.base i
  have := h.short hv i
  have hh : S*S ≤ Q := (sq S).ge.trans (hs.q_large (by decide))
  have ha := hs.charge (show 0 < 10 by decide) Q
  rw [pow_zero,mul_one] at ha
  omega

end VASS.Ordinary.Raw.Terminal
