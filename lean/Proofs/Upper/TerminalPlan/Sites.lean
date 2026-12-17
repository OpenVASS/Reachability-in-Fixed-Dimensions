import Statements.TerminalPlan
import Proofs.Upper.TerminalScale.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel Linear Linear.Ordered

noncomputable section

variable {d h l r s k K c M N P R W S Q T D E H p q : ℕ}
  {I J : Type} {F : I → Journey d} {Y : J → Site d} {G : List (Arc d)}
  {U V : Finset (Fin d)} {A : Resources}


theorem Resources.Valid.binary (h : A.Valid s c K) : s ≤ 2^A.M :=
  h.size.trans Nat.lt_two_pow_self.le

theorem Resources.Valid.exterior (h : A.Valid s c K) : s ≤ 2^(A.R+A.M) :=
  h.binary.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))

theorem Listed.low {t : Chain d} (ht : Listed F s t) (ha : A.Valid s c K)
    (hf : ∀ i, A.Offers (F i)) : LowData A.M A.R A.N t := by
  induction t with
  | visit W =>
    obtain ⟨i,rfl⟩ := ht
    exact hf i
  | bridge x y => exact fun i => (ht i).trans ha.exterior
  | join u v a b =>
    obtain ⟨e,z,w⟩ := ht
    exact ⟨e,a z,b w⟩

theorem Slice.Proposes.assigned {B : Slice d} {j : Check d}
    (h : B.Proposes G Y A.height A.S j) (hy : ∀ t, A.Lists (Y t)) :
    B.Assigned G A.height A.M A.S A.Q A.T j := by
  obtain ⟨⟨t,ht⟩,hs,hp,hw,hb⟩ := h
  obtain ⟨n,P,x,hx⟩ := (show A.Lists (B.site j) from ht ▸ hy t)
  refine ⟨hs,hp,hw,n,A.M,P,x,le_rfl,hx,?_⟩
  intro a b eq i hi hr
  have hxi := hx.check i (hw.symm ▸ hi)
  obtain ⟨hg,he⟩ := hb a b eq i hi hr
  exact ⟨hg,(le_min hxi.2.1 hxi.2.2).trans he⟩

theorem Slice.Proposed.ready {B : Slice d} (h : B.Proposed G V Y s A.height A.S D)
    (ha : A.Valid s c K) (hd : d ≤ s) (hy : ∀ t, A.Lists (Y t)) :
    B.Ready G V c A.height A.M A.W A.S A.Q A.T D := by
  refine ⟨⟨s,s,s, (elementary_mono _ (by omega)).trans ha.native, h.peak, ?_⟩,h.records,
    h.times.trans ha.size,fun j hj => (h.sites j hj).assigned hy,h.active,h.waiting⟩
  exact Nat.pow_le_pow_left (Nat.add_le_add_left ha.size _) _

theorem ProposedRoute.ready {x : Row d} {t : List (Slice d)}
    (h : ProposedRoute G V Y s A.height A.S D p q U x t)
    (ha : A.Valid s c K) (hd : d ≤ s) (hy : ∀ t, A.Lists (Y t)) :
    Route G V c A.M A.W A.S A.Q A.T D p q U x t := by
  induction h with
  | nil => exact .nil
  | cons hb e _ ih => exact .cons (hb.ready ha hd hy) e ih

end
end VASS.Ordinary.Raw.Terminal
