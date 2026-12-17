import Proofs.Upper.RankPass.Step
import Proofs.Upper.CarryBands.Count

/-! Use the entry cap both for the initial weight and for all
subsequent scan allowances. The numerical constants depend on
neither rank nor index. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Linear Linear.Ordered Linear.Grouping

variable {d r b t L X N w n a k : ℕ} {top : Bool} {P : Journey d → Prop} {s : Chain d}
  {e : Entry} {u : Tree d (Job d)} {j : Job d}

theorem run (a b g : ℕ) :
    ∃ c, ∀ {d r k t L : ℕ} {top : Bool} {P : Journey d → Prop}
      {s : Chain d} {e : Entry} {u : Tree d (Job d)},
      2 ≤ k → Paced top r k a → Lower r k t → (top = true → d = r+2) →
      0 < L → d ≤ L → Bounded L s.first → Bounded L s.last →
      L ≤ e.cap → e.cap = elementary g L → e.Fits e.cap →
      Tree.LiftAt Job.visit (Good top r b P e e.cap) r e.cap s u →
      (u.body Job.visit).size ≤ e.cap →
      ∃ K ≤ cutoff (k+1) c (max L t), Answer P s L K := by
  obtain ⟨z,hz⟩ := opening_bound g
  have f := elementary_start (id : ℕ → ℕ)
  obtain ⟨p,hp⟩ := (f.elementary z).add f
  obtain ⟨q,hq⟩ := step a b
  obtain ⟨c,hc⟩ := indexed_descent p q
  refine ⟨c,?_⟩
  intro d r k t L top P s e u hk scan lower mode pos dim first last hl eq fit hu hs
  let n := opening d e.cap + t
  let X := e.cap + t
  have hm : e.cap ≤ X := Nat.le_add_right ..
  have hn : X ≤ n := Nat.add_le_add_right (Nat.le_add_right ..) t
  have hn' : n ≤ elementary p (max L t) := by
    have bound : opening d e.cap ≤ elementary z L := by rw [eq]; exact hz d L dim
    exact (Nat.add_le_add (bound.trans (elementary_mono z (le_max_left L t)))
      (le_max_right L t)).trans (hp (max L t))
  have hw := Tree.weight_le (t := u) (fun i _ => fee_le e i hm)
  have w : u.weight (fee e X) ≤ n :=
    hw.trans ((initial_weight u e hs rfl).trans (Nat.le_add_right ..))
  have initial : Live top r b t L P s e X (u.weight (fee e X)) :=
    ⟨hl.trans hm,Nat.le_add_left ..,fit.mono hm,u,
      ⟨hu.valid.mono hm,hu.first,hu.last,hu.project,fun i hi => (hu.good i hi).mono hm⟩,
      hs.trans hm,rfl⟩
  have en := hm.trans hn
  exact hc k _ n (Answer P s L) (Live top r b t L P s e) hk hn'
    ⟨X,hn,_,w,initial⟩
    (fun _ _ => hq hk scan lower mode pos dim first last (dim.trans (hl.trans en)) en)

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
