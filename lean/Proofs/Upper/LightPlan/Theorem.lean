import Proofs.Upper.LightPlan.Line

/-! The three inexpensive ranges of the unshifted rule. A word
below the waiting-rank cutoff can defer all tests together. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

variable {U E n' : ℕ} {J : Finset (Fin d)}
variable {Q : Range} {Z : Space d} {B' : ℕ}

open Alphabet

theorem visits_end (hv : Visits G A a b cs) (hne : a < b) : b ≤ A.word.length+1 := by
  induction hv with
  | nil => exact (lt_irrefl _ hne).elim
  | @cons F b cs hF hcs ih =>
    rcases lt_or_ge (F.last+1) b with h|h
    · exact ih h
    exact h.trans (Nat.succ_le_succ hF.end_le)

theorem pooled_end (hpo : Pooled G A a b P k) (ho : OfferedList G A a b m) :
    b ≤ A.word.length := by
  obtain ⟨hab,cs,hcs,_⟩ := sliced ho hpo
  exact Nat.le_of_succ_le_succ (visits_end hcs (Nat.lt_succ_of_le hab))

theorem inherit_early (ih : Inherited Q e c (r-1)) (sc : Scene G A H L)
    (hd : Q (r-1) (rankOn H A.waiting) (silentSpace H A.waiting) T)
    (hl : b ≤ A.word.length) (ho : OfferedList G A a b m) (hp : Ledger.Paid T x m)
    (he : e ≤ f) :
    Choice G A T x a b m c (r-1) (fun B => price f (L+B)) R k 1 := by
  intro p q z hw
  refine ⟨p,q,⟨le_rfl,le_rfl,?_⟩,?_⟩
  · exact (Nat.add_le_add_left (Scan.width_mono d (Nat.le_add_left ..)) p).trans hw
  rw [one_mul]
  exact ih G A H T x m sc hd hl ho hp (price.mono he (Nat.le_add_right ..))

theorem light_plan : LightPlan := by
  obtain ⟨u,v,hproj⟩ := low_projection
  obtain ⟨e,t,f,g,hcard⟩ := card_selection
  refine ⟨u+e,v+t,u+f,g,?_⟩
  intro c hc
  have proj := hproj c (by omega)
  obtain ⟨card,hw⟩ := hcard c (by omega)
  constructor
  · intro j hj d L a l X h G A H T x m sc hd hl ho hp hX
    rcases hd with hd|hd
    · exact proj j hj G A H T x m sc hd hl ho hp ((price.mono (Nat.le_add_right ..)
        le_rfl).trans hX)
    obtain ⟨D,y,hD,hpay,hserv⟩ := ordinary_cases sc ho hp
      (hd.imp_right fun h => ⟨h.1,Nat.succ_le_succ h.2⟩)
    apply NestedWindows.map (card j hj G A H D y m sc hD hl ho hpay
      ((price.mono (Nat.le_add_left ..) le_rfl).trans hX) (h := h))
    exact fun M t _ _ => hserv M t _
  intro d r L a l P n k G A H T x m R hr sc hd hn hP hk hkind hpo ho hp hR p q z hab
  rcases hd with hd|hd
  · have h : LowProjection (r-1) (rankOn H A.waiting) (silentSpace H A.waiting) T :=
      by unfold LowProjection;omega
    have h₁ := inherit_early (R := R) (k := elementary g n) (proj (r-1) (by omega)) sc
      h (pooled_end hpo ho) ho hp (Nat.le_add_right u f) p q z hab
    simpa only [one_mul] using h₁
  obtain ⟨D,y,hD,hpay,hserv⟩ := ordinary_cases sc ho hp
    (hd.imp_right fun h => ⟨h.1,Nat.succ_le_succ h.2⟩)
  obtain ⟨i,l',hi,ha⟩ := hw G A H D y m R hr sc hD hn hP hk hkind hpo ho hpay hR p q z hab
  have hm := price.mono (Nat.le_add_left f u) (le_refl (L+R i))
  exact ⟨i,l',hi,NestedWindows.map (ha.relax le_rfl hm hm le_rfl)
    (fun M t _ _ => hserv M t _)⟩

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
