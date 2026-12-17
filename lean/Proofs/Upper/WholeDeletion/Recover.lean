import Proofs.Upper.WholeDeletion.Install

namespace VASS.Ordinary.Travel.Pricing.Shorten.Packing

variable {d k l L B C H M : ℕ} {I J K : Type} [DecidableEq K]
  {Q : K → Query d J} {A : K → I → Arc d → ℤ}
  {e y : K → Holding d} {w : List (Arc d)}

variable {u v : List (Var d K J)} {s : K × J} {a c : K}
  {n f p : Inventory d K (Var d K J)}
variable [DecidableEq J] [Fintype K]

theorem Encodes.obs_test_zero (h : Encodes Q e n) (A : K → I → Arc d → ℤ) (a : K) (j : J) :
    n.obs (slot Q A) (column Q A) (.inr (a,j)) = 0 := by
  rw [obs_test,h.exact,h.sign,sub_self]

theorem Encodes.norm [Fintype I] [Fintype J] (h : Encodes Q e n) (A : K → I → Arc d → ℤ) :
    normI (n.obs (installed Q A e) (column Q A)) = normI (observe A (words e)) := by
  change normI (n.obs (slot Q A) (column Q A)) = _
  rw [normI,Fintype.sum_sum_type]
  have he (s : K × J) : n.obs (slot Q A) (column Q A) (.inr s) = 0 :=
    h.obs_test_zero _ s.1 s.2
  simp only [he,obs_common,h.exact,Int.natAbs_zero,Finset.sum_const_zero,add_zero,normI]

theorem Encodes.retained (h : Encodes Q e n) (hs : n.splits p f)
    (hz : f.obs (slot Q A) (column Q A) = 0) (a : K) (j : J) :
    0 ≤ reading ((Q a).test j) (unpack p a) := by
  have he := h.obs_test_zero A a j
  rw [hs.obs,hz,add_zero,obs_test] at he
  rw [sub_eq_zero.mp he]
  exact Int.natCast_nonneg _

theorem Encodes.recover (h : Encodes Q e n) (hs : n.splits p f)
    (hz : f.obs (slot Q A) (column Q A) = 0) (a : K)
    (hv : (installed Q A e a).valid (p.word a) ((e a).peak+C)) :
    ∃ y, Holding.Revision (Q a) C (e a) y (unpack f a) := by
  have hsplit := split_unpack hs a
  have hgp := split_groups hs a
  have hwp := hs.1 a
  have hpos := h.retained hs hz a
  rw [h.exact,words] at hsplit
  rw [h.pieces_eq] at hgp
  rw [h.path_eq] at hwp
  unfold installed at hv
  cases he : e a with
  | walk w M =>
    rw [he] at hsplit hgp hv
    have hnil := (List.append_eq_nil_iff.mp (List.perm_nil.mp hgp)).1
    have eq : unpack p a = p.word a := by simp [unpack,hnil]
    rw [eq] at hsplit
    simp only [Holding.active,one_ne_zero,if_false,Holding.peak] at hv
    exact ⟨.walk (p.word a) (M+C),hsplit,⟨hv.1,fun j => by rw [← eq];exact hpos j⟩,hv.2,le_rfl⟩
  | pile bs =>
    rw [he] at hsplit hgp hwp
    have hnil := (List.append_eq_nil_iff.mp (List.perm_nil.mp hwp)).1
    rw [unpack,hnil,List.nil_append] at hsplit
    exact ⟨.pile (groups a p.extra),hsplit,(List.prefix_append _ _).sublist.subperm.trans
      hgp.subperm⟩

end VASS.Ordinary.Travel.Pricing.Shorten.Packing
