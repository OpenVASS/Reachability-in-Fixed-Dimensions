import Proofs.Upper.WholeDeletion.Recover

namespace VASS.Ordinary.Travel.Pricing.Shorten.Packing

variable {d k l L B C H M : ℕ} {I J K : Type} [DecidableEq K]
  {Q : K → Query d J} {A : K → I → Arc d → ℤ}
  {e y : K → Holding d} {w : List (Arc d)}

variable {u v : List (Var d K J)} {s : K × J} {a c : K}
  {n f p : Inventory d K (Var d K J)}

variable [DecidableEq J] [Fintype K] [Fintype J] [Fintype I]

theorem Encodes.apply (h : Encodes Q e n) (hl : 1 ≤ L)
    (hi : Fintype.card I + Fintype.card K * Fintype.card J ≤ l) (hc : Fintype.card K ≤ l)
    (short : Shortening d k l ((B+1)*L) C H)
    (hq : ∀ a, (Q a).Ready L) (hk : ∀ a, (Q a).guard.card ≤ k)
    (ha : ∀ a, Limited (Q a).graph (A a) L) (hs : ∀ a, (e a).sound (Q a) B)
    (hh : ∀ a, (e a).high (Q a) H)
    (hn : ((B+1)*C) * (normI (observe A (words e)) + peaks e) < lengthSum (words e)) :
    ∃ y f, Deletion Q A ((B+1)*C) e y f := by
  have hsm : small n.extra B := fun a w hw =>
    ⟨(h.blocks hs a w hw).nonempty,(h.blocks hs a w hw).length⟩
  have ht : C * (normI (n.obs (installed Q A e) (column Q A)) + peaks e) < n.amount := by
    rw [h.norm]
    apply Nat.lt_of_mul_lt_mul_left (a := B+1)
    rw [← mul_assoc]
    exact hn.trans_le (by rw [← h.exact];exact length_le hsm)
  have hp : Fintype.card (I ⊕ K × J) ≤ l := by
    rwa [Fintype.card_sum,Fintype.card_prod]
  obtain ⟨p,f,hsplit,hpos,hle,hzero,hv⟩ :=
    short hp hc (installed Q A e) (column Q A) n (fun a => (e a).peak)
      (installed_bounded hq ha hk e)
      (column_bound hl hq ha (fun a w hw => ⟨(h.blocks hs a w hw).sub,(hsm _ _ hw).2⟩))
      (fun a => by rw [h.path_eq];exact installed_valid (hs a) A)
      (fun a => by rw [h.path_eq];exact installed_high (hh a) A) ht
  change f.obs (slot Q A) (column Q A) = 0 at hzero
  have hf : small f.extra B := fun a w hw =>
    hsm a w (hsplit.2.subset (List.mem_append_right _ hw))
  choose y hy using fun a => h.recover hsplit hzero a (hv a)
  refine ⟨y,unpack f,fun a => (hy a).mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),
    positive hf hpos hzero,(length_le hf).trans (Nat.mul_le_mul_left _ hle),?_⟩
  funext i
  rw [← obs_common f Q A i,hzero];rfl

end VASS.Ordinary.Travel.Pricing.Shorten.Packing

namespace VASS.Ordinary.Travel.Pricing.Shorten

theorem whole_deletion : WholeDeletion := by
  classical
  intro d I J K iI iJ iK Q A e k l L B C H hl hi hc short hq hk ha hs hh hn
  obtain ⟨n,h⟩ := Packing.encode_all hs
  exact h.apply hl hi hc short hq hk ha hs hh hn

end VASS.Ordinary.Travel.Pricing.Shorten
