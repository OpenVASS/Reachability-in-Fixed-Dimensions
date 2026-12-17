import Proofs.Upper.GuardCuts.Cut
import Proofs.Upper.GuardCuts.Middle

/-! One comparison eliminates one guard on each outer part.
The two possible crossing edges need no recursive hypothesis. -/

namespace VASS.Ordinary.Raw.Cut

open Chain Journey
variable {d L D F E M N B t n : ℕ}
    {G H u v w : List (Arc d)} {x y z : Config d}
    {J K : Journey d} {S : Finset (Fin d)}
    {i j : Fin d} {π : Price d}

def Handles (G : List (Arc d)) (L : ℕ) (S : Finset (Fin d)) (D : ℕ) :=
  ∀ K : Journey d, K.graph = G → Live L S K → HasPorts K D

theorem split (hd : d ≤ L) (hk : cycleRank G ≤ 3) (hm : Middle t)
    (hij : i ≠ j) (hπ : Comparison π G i j (compareBound L))
    (hi : Handles G L (S.erase i) D) (hj : Handles G L (S.erase j) D) :
    Handles G L S (2*D+extra t L) := by
  rintro ⟨G,w,x,y⟩ rfl h
  let E := D+compareBound L+d+4
  refine HasPorts.enlarge (once (D := E) (E := middle t L+E+L+8) h hd
    (fun z => 0 < π.level z) ?_ ?_) ?_
  · intro u z hl he
    exact (comparison_ports ⟨G,u,x,z⟩ i j π _ D (u.length*L) hij hπ).2 (le_of_not_gt he)
      (hj _ rfl (hl.remove j))
  · intro v z hr hz
    refine once (D := middle t L) (E := E) hr hd (fun r => compareBound L ≤ π.level r) ?_ ?_
    · intro u r hl he
      exact hm _ _ _ hd hl.served hk hπ.proper hz (lt_of_not_ge he)
    · intro u r hu he
      exact (comparison_ports ⟨G,u,r,y⟩ i j π _ D (u.length*L) hij hπ).1 he (hi _ rfl (hu.remove i))
  · unfold E extra
    omega

theorem solve {c : ℕ} (hd : d ≤ L) (hk : cycleRank G ≤ 3)
    (hs : Separated G) (hm : Middle t) (hc : extra t L ≤ elementary c L)
    (hh : ∀ K : Journey d, K.graph = G → Served L K → Incomparable K L → HasPorts K D)
    (hn : S.card ≤ n) : Handles G L S ((D+elementary c L)*3^n) := by
  induction n generalizing S with
  | zero =>
    intro J he h
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst S
    refine (hh J he h.served ?_).enlarge (by simp)
    exact fun i _ _ _ _ _ => Or.inl (h.other i (by simp))
  | succ n ih =>
    have h₀ : D+elementary c L ≤ (D+elementary c L)*3^n :=
      Nat.le_mul_of_pos_right _ (by positivity)
    intro J he h
    by_cases he' : Incomparable J L
    · exact (hh J he h.served he').enlarge
        ((Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    unfold Incomparable at he'
    push Not at he'
    obtain ⟨i,j,hij,hi,hj,hc',hi',hj'⟩ := he'
    have hmem (l) (hl : ¬Reserved J L l) : (S.erase l).card ≤ n := by
      have h₁ : l ∈ S := of_not_not fun e => hl (h.other l e)
      have := Finset.card_erase_lt_of_mem h₁
      omega
    obtain ⟨π,hπ⟩ := comparison_rule _ _ _ _ h.served.length h.served.updates
      (by rw [he];exact hs) hij hi hj hc'
    rw [he] at hπ
    have h₁ := split hd hk hm hij hπ (ih (hmem i hi')) (ih (hmem j hj'))
    refine (h₁ J he h).enlarge ?_
    rw [pow_succ,← mul_assoc (D+elementary c L) (3^n) 3]
    omega

end VASS.Ordinary.Raw.Cut
