import Proofs.Upper.TerminalPlan.Panel
import Proofs.Upper.Joint.Model

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel Linear Linear.Ordered

noncomputable section

variable {d h l r s k K c M N P R W S Q T D E H p q : ℕ}
  {I J : Type} {F : I → Journey d} {Y : J → Site d} {G : List (Arc d)}
  {U V : Finset (Fin d)} {A : Resources}


theorem Resources.Valid.scale_bounds (ha : A.Valid s c K) : s ≤ A.S ∧ A.S ≤ A.height := by
  obtain ⟨P,_,sc⟩ := ha.scale
  have hh : s ≤ elementary c (s+s+s) := le_trans (by omega) (elementary_ge _ _)
  have h : A.S ≤ allowance A.S := Nat.le_self_pow (by decide) _
  exact ⟨hh.trans (ha.native.trans sc.exponent),
    (h.trans (Nat.le_add_right ..)).trans ((Nat.le_add_right ..).trans
      (Nat.le_self_pow (by positivity) _))⟩

theorem terminal_plan : TerminalPlan := by
  obtain ⟨c,hc⟩ := report_rule
  obtain ⟨a,ha⟩ := terminal_scale c
  refine ⟨a,?_⟩
  intro I J _ _ d F Y s hs hd hi hj hf hy K
  obtain ⟨A,hA,lo,hi⟩ := ha F Y s hs hd hi hj hf hy
  obtain ⟨P,hp,sc⟩ := hA.scale
  refine ⟨A.height,hA.peaks,A.S,hA.scale_bounds.1,hA.scale_bounds.2,?_⟩
  intro h L Z E hL ho
  have prep := hL.prepared hA hd lo hi
  rcases hc L A.M P A.R A.N A.W A.S A.Q A.T Z E hA.positive sc hA.fits hp prep
      (fun i => (ho i).enlarge hA.size) with cl|⟨i,b,j,hm,hb⟩|⟨i,m,f,hr⟩
  · exact .inl (Exec.weaken cl (hA.length h prep.count))
  · exact .inr (.inl ⟨i,b,j,hm,hb.trans hA.marks⟩)
  · have hmk : A.M ≤ K := by
      have := hA.bounded
      dsimp [K]
      omega
    have hl := (prep.high i).length
    exact .inr (.inr ⟨i,A.M,A.R,m,f,hr,hA.size,hmk,hA.rates,
      hA.prices d prep.dim _ hl _,hA.store d prep.dim _ hl _⟩)

end
end VASS.Ordinary.Raw.Terminal
