import Proofs.Upper.PackedSupport.Band

/-! Apply the protected-prefix theorem with its price fixed
before choosing the bands. Every compressed visit interval
has the original word, even across the two designated cuts. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection

variable {d P L M a b c e h i j k l n r X M' h' n' : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D : Finset (Fin d)}
    {x y z : Stock d} {p q m t : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}

namespace Plain

variable {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
variable {u v w : List (Stock d)} {s : Stock d} {us vs : List (Visit d P)} {I : Letter d P}
variable {es gs : List (Visit d P)} {Ω : Finset (Letter d P)} {N Q : ℕ}
variable {S : Finset (Fin d)} {ℓ K : ℕ} {r₀ : ℝ} {ys ws : List (Visit d P)}

private theorem supply_nonempty (hv : Visits G A a b (F::us)) (hp : PoolsAt G A (F::us))
    (hb : LetterBlocks n (F::us)) (hw : Ω.Nonempty) (hk : 0 < k)
    (hs : Greedy.Complete Visit.letter Ω k (F::us)) :
    ∃ vs, VisitPack G A a b (F::us) (F::vs) ∧ vs.length ≤ k*n ∧
      Greedy.Complete Visit.letter Ω k (F::vs) := by
  cases k with
  | zero => contradiction
  | succ k => exact pack_supply _ _ _ _ _ hv hp hb hw hs

theorem packed_support : PackedSupport := by
  obtain ⟨c,htm⟩ := prefix_support
  refine ⟨c,?_⟩
  intro d P n K a b L N ℓ G A H Z B T R S x cs us es vs F E Ω r β U H₀
    C V ys ws h hg hK hret hv hp hb hu ht hc hf hcone hrow hz hpaid htr
    hr hrk hs hgap hpos hfail hle hβ hcost hvalid hx hh ho hrep
  have hΩ : Ω.Nonempty := ⟨F.letter,hu F (by simp [ws,ys])⟩
  obtain ⟨k,hy,hv'⟩ := Visits.divide (cs := ys) (ds := vs) hv
  obtain ⟨j,hu',he⟩ := Visits.divide (cs := cs++(F::us)) (ds := E::es) hy
  obtain ⟨i,hcs,hus⟩ := hu'.divide
  obtain rfl : F.first = i := hus.bounds.1
  obtain ⟨py,pv⟩ := PoolsAt.divide (cs := ys) (ds := vs) hp
  obtain ⟨pu,pe⟩ := PoolsAt.divide (cs := cs++(F::us)) (ds := E::es) py
  obtain ⟨pcs,pus⟩ := pu.divide
  obtain ⟨by₁,bv⟩ := LetterBlocks.split (cs := ys) (ds := vs) hb
  obtain ⟨bu,be⟩ := LetterBlocks.split (cs := cs++(F::us)) (ds := E::es) by₁
  obtain ⟨bcs,bus⟩ := bu.split
  obtain ⟨t,ht',D,hD,hceil,vs',hv₁,nv,hpeak⟩ := packed_band hvalid hv' pv bv hrep
  obtain ⟨qs,hq,nq⟩ := pack_visits G A cs hcs pcs bcs
  obtain ⟨us',hu₁,nu,hc'⟩ := supply_nonempty hus pus bus hΩ (Finset.card_pos.mpr ht) hc
  obtain ⟨es',he₁,ne⟩ := pack_first he pe be
  have hy₁ := (hq.append hu₁).append he₁
  have hw₁ := hy₁.append hv₁
  have hlen := support_length nq nu ne nv F E
  have hu₂ : Greedy.Uses Visit.letter Ω (qs++(F::us')) :=
    (hq.append hu₁).uses (fun Y hY =>
      hu _ (List.mem_append_left _ (List.mem_append_left _ hY)))
  have hv₂ : Greedy.Uses Visit.letter Ω vs' :=
    hv₁.uses (fun Y hY => hu _ (List.mem_append_right _ hY))
  obtain ⟨fs,hfs⟩ := htm G A H Z T R D S x qs us' es' vs' F E Ω (moves ws) r
    (B.small ℓ t) (B.supply ℓ) β (B.high ℓ) U hg hK hret hq.visits hu₁.visits
    he₁.visits hv₁.visits hq.pools hlen hu₂ hv₂ hc' (he₁.full hf) (hw₁.subcones hcone)
    hrow (by rw [hw₁.word];exact budget_iff.mpr le_rfl) hz.funds hz.grant
    (by rw [hw₁.word];exact hpaid) (by rw [hw₁.word];exact htr)
    hD hr hrk hs hgap hpos hfail (hle.trans (hvalid.increasing ℓ (Nat.zero_le _)))
    (hvalid.part _).1.le (hvalid.part _).2.1 hβ hcost (hvalid.affordable _ _ (by omega))
    (hvalid.part _).2.2 (hx.trans (hvalid.increasing ℓ (Nat.zero_le _)))
    (by rw [hy₁.word];exact hh.trans (hvalid.increasing ℓ (Nat.zero_le _)))
    (by rw [hy₁.word]; exact ho) (hy₁.ceiling hceil) (by rw [hy₁.word];exact hpeak)
  have htail := (hu₁.visits.append he₁.visits).append hv₁.visits
  rw [List.cons_append,List.cons_append] at htail
  refine ⟨qs,fs,_,hq.word,?_,hfs.aligned.length.symm.le.trans nq,?_,htail,hfs⟩
  · simpa only [ws,ys,List.append_assoc,List.cons_append] using hw₁.word
  simp only [List.length_append,List.length_cons] at hlen ⊢
  omega

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
