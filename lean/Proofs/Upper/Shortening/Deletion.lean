import Proofs.Upper.Shortening.Orthant

namespace VASS.Ordinary.Travel.Pricing.Shorten

variable {d k l L M B H : ℕ} {I K U : Type} {A : I → U → ℤ}
  {n y f : Inventory d K U} {D : K → Slot d I} {s : Slot d I} {w : List (Arc d)}
  {u v : List U} {bs : List (List U)}

theorem total_perm (A : I → U → ℤ) (h : u.Perm v) : total A u = total A v :=
  funext fun i => (h.map (A i)).sum_eq

theorem find_zero [Fintype I] (hl : Fintype.card I ≤ l)
    (hb : ∀ i a, a ∈ u → (A i a).natAbs ≤ L)
    (h : baseSize l L * normI (total A u) < u.length) :
    ∃ v w, (v ++ w).Perm u ∧ 1 ≤ w.length ∧ w.length ≤ baseSize l L ∧ total A w = 0 := by
  classical
  obtain ⟨ps,hp,he⟩ := same_sign_chunks hl hb
  by_cases ex : ∃ w ∈ ps, 1 ≤ w.length ∧ total A w = 0
  · obtain ⟨w,hw,hw₁,hw₂⟩ := ex
    have hi := (List.perm_cons_erase hw).flatten
    rw [List.flatten_cons] at hi
    exact ⟨_,w,List.perm_append_comm.trans (hp.trans hi).symm,hw₁,(he _ hw).1,hw₂⟩
  have hlen (w) (hw : w ∈ ps) : w.length ≤ baseSize l L * normI (total A w) := by
    by_cases hn : normI (total A w) = 0
    · have h0 : ¬ 1 ≤ w.length := fun h1 => ex ⟨w,hw,h1,normI_eq_zero.mp hn⟩
      omega
    exact (he _ hw).1.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn))
  have hu := (orthant_size (fun a ha => (he a ha).2) hlen).2
  rw [← hp.length_eq,← total_perm A hp] at hu
  exact (h.not_ge hu).elim

theorem Slot.valid.increase (h : s.valid w M) (he : M ≤ B) : s.valid w B :=
  ⟨h.1,fun _ _ ht _ hi => (h.2 _ _ ht _ hi).trans (Int.ofNat_le.mpr he)⟩

theorem Slot.high.empty (h : s.high w H) (he : s.guard.card ≤ 0) : w = [] := by
  by_contra hn
  refine h hn ⟨[],w,rfl,fun i hi => ?_⟩
  exact (Nat.not_lt_of_le he (Finset.card_pos.mpr ⟨i,hi⟩)).elim

end VASS.Ordinary.Travel.Pricing.Shorten
