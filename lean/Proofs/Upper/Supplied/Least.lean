import Statements.Supplied
import Proofs.Upper.LinearMargin.Theorem

namespace VASS.Ordinary.Raw.Reward

open Bounds Chain
variable {d L M N B D E F K T : ℕ} {J : Journey d}
    {G H w u v : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {C : Chart d} {σ : ℤ}

theorem least (h : NearBoundary J M F) :
    ∃ π : Price d, π.Proper J.graph ∧ π.Small M ∧ F*π.total J.start J.finish ≤ distance J ∧
      ∀ p : Price d, p.Proper J.graph → p.Small M →
        π.total J.start J.finish ≤ p.total J.start J.finish := by
  classical
  obtain ⟨p,hp,hs,hf⟩ := h
  have he : ∃ n, ∃ q : Price d, q.Proper J.graph ∧ q.Small M ∧ q.total J.start J.finish = n :=
    ⟨_,p,hp,hs,rfl⟩
  obtain ⟨π,h₁,h₂,h₃⟩ := Nat.find_spec he
  have ha (r : Price d) (hr : r.Proper J.graph) (hb : r.Small M) :=
    h₃.le.trans (Nat.find_min' he ⟨r,hr,hb,rfl⟩)
  exact ⟨π,h₁,h₂,(Nat.mul_le_mul_left _ (ha p hp hs)).trans hf,ha⟩

theorem Supplied.mono (h : Supplied J π K) (hk : K ≤ M) : Supplied J π M := by
  obtain ⟨m,C,W,hc,hm,hs,hw,hl,hq⟩ := h
  exact ⟨m,C,W,hc,hm.trans hk,hs.trans hk,hw,hl.trans hk,
    fun _ hr he => hq _ hr ((Nat.mul_le_mul_left _ hk).trans_lt he)⟩

end VASS.Ordinary.Raw.Reward
