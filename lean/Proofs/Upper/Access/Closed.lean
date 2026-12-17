import Proofs.Upper.Access.Return
import Proofs.Upper.Eliminate.Uniform

/-! One elementary allowance works before either access word is
chosen. The same modulus can be imposed at the two exterior controls. -/

namespace VASS.Ordinary.Access

open Depth Bounds

variable {d D H : ℕ} {A : Instance d} {w : List (Arc d)}

def reserve (s : ℕ) := 2*s + s*(2*s * s^s + 2*s)

def high (A : Instance d) (D H : ℕ) :=
  H+2^A.size*extra (controls A.graph).card d D

theorem reserve_le (A : Instance d) (D H : ℕ) :
    extra (controls A.graph).card d D ≤ reserve (A.size+D+H) := by
  let s := A.size+D+H
  have hq : (controls A.graph).card ≤ 2*s :=
    (control_count _).trans (Nat.mul_le_mul_left _ (A.count_le.trans (by dsimp [s];omega)))
  have hv : D^d ≤ s^s := by
    by_cases hp : 0 < s
    · exact (Nat.pow_le_pow_left (by dsimp [s];omega : D ≤ s) _).trans
        (Nat.pow_le_pow_right hp (A.width_le.trans (by dsimp [s];omega)))
    have he : d = 0 := Nat.eq_zero_of_le_zero
      (A.width_le.trans (by dsimp [s] at hp;omega))
    simp [he,Nat.eq_zero_of_not_pos hp]
  exact Nat.add_le_add hq (Nat.mul_le_mul (by omega)
    (Nat.add_le_add (Nat.mul_le_mul hq hv) hq))

theorem reserve_elementary : Within Price.family reserve := by
  have h := Price.basic
  have t := (Within.const 2).mul h
  exact t.add (h.mul ((t.mul (h.pow h)).add t))

theorem budget_all :
    ∃ c, ∀ {d : ℕ} (A : Instance d) (D H : ℕ),
      let q := (controls A.graph).card
      let h := high A D H
      max (length q (2^A.size) h d) (peak q (2^A.size) h d) + extra q d D ≤
        elementary c (A.size+D+H) := by
  obtain ⟨a,ha⟩ := allowance_elementary
  have h := Price.basic
  obtain ⟨c,hc⟩ := ((h.add (h.add (((Within.const 2).pow h).mul
    reserve_elementary))).elementary a).add reserve_elementary
  refine ⟨c,?_⟩
  intro d A D H q t
  let s := A.size + D + H
  have hs : A.size ≤ s := by unfold s;omega
  have he := reserve_le A D H
  have ht : A.size+t ≤ s + (s+2^s*reserve s) :=
    Nat.add_le_add hs (Nat.add_le_add (by unfold s;omega)
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hs) he))
  exact (Nat.add_le_add ((budget A t).trans ((ha _).trans (elementary_mono a ht))) he).trans
    (hc s)

theorem closed_ends (hd : 0 < D) (hr : ReachControl A.graph A.target.pc A.source.pc)
    (hw : Run A.graph A.source w A.target)
    (hp : Separate A.graph A.source w Finset.univ
      (peak (controls A.graph).card (2^A.size) (high A D H) d)) :
    ClosedEnds A D H (length (controls A.graph).card (2^A.size) (high A D H) d +
      extra (controls A.graph).card d D) := by
  refine ⟨fixed_access _ _ _ D H (data A) hd _ _ _ hw hr hp,?_⟩
  obtain ⟨r,hr⟩ := hr
  obtain ⟨v,z,hv,he,hn,hz,hl⟩ := fixed_access _ _ _ D H (data_back A) hd _ _ _
    hw.reverse ⟨_,hr.reverse⟩ (hp.reverse hw)
  have hu := hv.reverse
  rw [back_back] at hu
  exact ⟨back v,z,hu,he,neutral_back hn,hz,by simpa using hl⟩

theorem ClosedEnds.mono {L M : ℕ} (h : ClosedEnds A D H L) (e : L ≤ M) :
    ClosedEnds A D H M := by
  obtain ⟨⟨u,x,hu,hx,hn,hd,hl⟩,v,y,hv,hy,hm,he,hf⟩ := h
  exact ⟨⟨u,x,hu,hx,hn,hd,hl.trans e⟩,v,y,hv,hy,hm,he,hf.trans e⟩

theorem split : Access.Split := by
  obtain ⟨c,hc⟩ := budget_all
  refine ⟨c,?_⟩
  rintro d A D H hd hr ⟨w,hw⟩ L
  let q := (controls A.graph).card
  let Z := peak q (2^A.size) (high A D H) d
  have hb := hc A D H
  by_cases hp : Separate A.graph A.source w Finset.univ Z
  · exact Or.inr ((closed_ends (H := H) hd hr hw hp).mono
      ((Nat.add_le_add_right (le_max_left _ _) _).trans hb))
  obtain ⟨i,u,hu,hl,he⟩ := not_separate (A := A) hw hp
  have hZ : Z ≤ L := (le_max_right _ _).trans ((Nat.le_add_right _ _).trans hb)
  exact Or.inl ⟨i,w.length,u,hu,hl,fun r s y er hs => (he r s y er hs).trans hZ⟩

end VASS.Ordinary.Access
