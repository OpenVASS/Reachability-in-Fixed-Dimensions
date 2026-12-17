import Proofs.Upper.Rounds.Visits

/-! A dyadic schedule. M rounds of size b can buy M*b units of
stock, enough to double the next round size. Only the final phase
can be incomplete. -/

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g b : List (Arc d)} {cs : List (List (Arc d))}


theorem phase (hl : G.length ≤ L) (hv : BoundUpdates G V) (hs : Supply G p C U cs)
    (he : effort cs.flatten ≤ M) (hk : k ≤ m*B) :
    ∃ w, Schedule G p C U cs.flatten w k (m*connections L V cs.length) (M*B) := by
  induction m generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    subst k
    exact ⟨[],.empty ..⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hk ⊢
    obtain ⟨w,hw⟩ := ih (k := k-B) (by omega)
    obtain ⟨v,hv',hb⟩ := single_round hl hv hs.1 (min k B)
    have ht : min k B * effort cs.flatten ≤ M*B := by
      rw [Nat.mul_comm M]
      exact Nat.mul_le_mul (min_le_right ..) he
    have ha : Schedule G p C U cs.flatten v (min k B) (connections L V cs.length) (M*B) :=
      ⟨hv',hb,protected_effort (hv'.price.trans (Nat.add_le_add_right ht _))⟩
    have hg := hw.append ha hs (Nat.le_add_right ..)
    rw [show k-B + min k B = k by omega] at hg
    exact ⟨_,hg⟩

theorem doubling (hl : G.length ≤ L) (hv : BoundUpdates G V) (hs : Supply G p C U cs)
    (he : effort cs.flatten ≤ M) (hk : k + M ≤ M*2^n) :
    ∃ w, Schedule G p C U cs.flatten w k (roundCost L V cs.length M n) M := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero,Nat.mul_one] at hk
    have : k = 0 := by omega
    subst k
    exact ⟨[],.empty ..⟩
  | succ n ih =>
    rw [pow_succ,← Nat.mul_assoc] at hk
    rw [roundCost,Nat.succ_mul]
    by_cases h : k+M ≤ M*2^n
    · obtain ⟨w,hw⟩ := ih h
      exact ⟨w,hw.mono (Nat.le_add_right ..) le_rfl⟩
    have hm : M ≤ M*2^n := Nat.le_mul_of_pos_right _ (by positivity)
    let s := M*2^n - M
    obtain ⟨w,hw⟩ := ih (k := s) (by unfold s;omega)
    obtain ⟨v,ht⟩ := phase hl hv hs he (m := M) (B := 2^n) (k := k-s) (by unfold s;omega)
    have hg := hw.append ht hs (by unfold s;omega)
    rw [show s+(k-s) = k by unfold s;omega] at hg
    exact ⟨_,hg⟩

theorem prescribed : Prescribed := by
  intro d G p L V M n k C U cs hl hv hs hm he hk
  have hb : k+M ≤ M*2^n := by
    have h₀ := Nat.le_mul_of_pos_right k hm
    have h₁ := Nat.mul_le_mul_right M hk
    rw [Nat.succ_mul,Nat.mul_comm (2^n)] at h₁
    omega
  obtain ⟨w,hw⟩ := doubling hl hv hs he hb
  exact ⟨w,hw.copies,(hw.small.mono (Nat.add_le_add_right he _)).union hw.large,
    hw.copies.price.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _),hw.copies.error⟩

end VASS.Ordinary.Travel
