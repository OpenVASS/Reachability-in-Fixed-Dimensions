import Statements.DetectingBlock
import Proofs.Upper.DetectingTests.Theorem
import Proofs.Upper.PaidSections.Pure

/-! Pack at most the original number of visits in the prefix.
In the pooled part retain only the supply sections, payment
and witnesses of the repeated peaks. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {Ω Ω' : Finset (Mark d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)
variable {g f s K : ℕ} {U : ℝ} {us es vs : List (View d P)}
variable {i' b' : ℕ} {us' : List (View d P)}
variable {t₀ : ℕ} {Z' : Reservation d}
variable {K₀ v₀ i₁ i₂ m₀ n₀ j₀ : ℕ} {U₁ : ℝ} {I : Letter d P}
    {Γ : Finset (Letter d P)} {m₁ m₂ u₁ v₁ : List (Stock d)}

theorem discard (h : Preserves p (q++m)) (hz : m.sum = 0) : Preserves p q := by
  obtain ⟨h₁,h₂⟩ := h
  rw [List.sum_append,hz,add_zero] at h₁
  rw [expense_append] at h₂
  exact ⟨h₁,(le_add_of_nonneg_right (expense_nonneg m)).trans h₂⟩

theorem detecting_block : DetectingBlock := by
  obtain ⟨e,f,hblock⟩ := face_block
  obtain ⟨c,hc₀⟩ := support_price e f 0
  refine ⟨c,?_⟩
  intro d P n K a b L ℓ G A H B T R x cs us es vs F E Ω U H₀
    C V ys ws h hg hK hret hv hp hb hu ht hc hf hpaid hr hdet hvalid hx hh ho hrep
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
  obtain ⟨us',hu₁,nu,hc'⟩ : ∃ us', VisitPack G A F.first j (F::us) (F::us') ∧
      us'.length ≤ T.card*n ∧ Greedy.Complete Visit.letter Ω T.card (F::us') := by
    have hpos := Finset.card_pos.mpr ht
    obtain ⟨t,ht'⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [ht'] at hc ⊢
    exact pack_supply _ _ _ _ _ hus pus bus hΩ hc
  obtain ⟨es',he₁,ne⟩ := pack_first he pe be
  have hy₁ := (hq.append hu₁).append he₁
  have hw₁ := hy₁.append hv₁
  have hlen := support_length nq nu ne nv F E
  have hu₂ : Greedy.Uses Visit.letter Ω (qs++(F::us')) :=
    (hq.append hu₁).uses (fun Y hY =>
      hu _ (List.mem_append_left _ (List.mem_append_left _ hY)))
  have hv₂ : Greedy.Uses Visit.letter Ω vs' :=
    hv₁.uses (fun Y hY => hu _ (List.mem_append_right _ hY))

  obtain ⟨h₁,h₂,_⟩ := hc₀ d (supportSize d n) P 1 K
  have hs := (hvalid.low ℓ).1.le.trans (hvalid.increasing ℓ (Nat.zero_le t))
  have hsub : Subcones (Finset.univ : Letter d 1) (qs++(F::us')++(E::es')) :=
    fun _ _ _ _ => univ_letter _
  have hα := hvalid.part ℓ
  obtain ⟨fs,m,p,q,hb₀,_⟩ := hblock G A H T R D x qs (F::us') (E::es') vs' Ω
    Finset.univ (moves ys) (B.small ℓ t) (B.supply ℓ) 0 hg hsub
    (by rw [hy₁.word];exact budget_iff.mpr le_rfl) hK hret hD hr hq.visits hu₁.visits
    he₁.visits hv₁.visits hlen (by rw [hw₁.word];exact hpaid) hu₂ hv₂ hc' (he₁.full hf)
    hα.1.le hα.2.1 le_rfl hs (hy₁.ceiling hceil)
    (hx.trans (hvalid.increasing ℓ (Nat.zero_le _)))
    (by rw [hy₁.word];exact hh.trans (hvalid.increasing ℓ (Nat.zero_le _)))
    (fun i hi => by
      rw [hy₁.word]
      exact outside_four hα.1.le (ho i hi).2.2 hα.2.2 hs h₁ (hvalid.affordable _ _ (by omega))
        (ho i hi).1 (ho i hi).2.1 (hvalid.positive ℓ).le)
    (fun i hi => by
      obtain ⟨ts,ht,hv⟩ := hpeak i hi
      rw [hy₁.word]
      exact ⟨ts,ht,(mul_le_mul_of_nonneg_right h₂ hs).trans hv⟩)
  have hzero := hdet.zero (net_silent hg hy₁.visits hb₀.large) hb₀.zero
  have htail := (hu₁.visits.append he₁.visits).append hv₁.visits
  have ha := hb₀.first.append hb₀.last
  rw [List.cons_append,List.cons_append] at htail ha
  refine ⟨fs,_,m++p,hb₀.aligned.length.symm.le.trans nq,?_,hb₀.visits,
    hq.pools.fixed hb₀.aligned,htail,ha,hb₀.retained,hb₀.free,?_,?_⟩
  · simp only [List.length_append,List.length_cons] at hlen ⊢
    omega
  · rw [←List.append_assoc]
    exact hb₀.direct (by simp [hzero])
  rw [←List.append_assoc,← hw₁.word]
  exact discard hb₀.account hzero

theorem transfer (hs : Plan G A T x a b q c j k L h) (he : Preserves p q) :
    Plan G A T x a b p c j k L h := by
  apply NestedWindows.map hs
  rintro _ _ _ _ ⟨ts,hp,hn,hacc,hq⟩
  exact ⟨ts,hp,hn,he.trans hacc,hq⟩

theorem detecting_payment : DetectingPayment := by
  intro d P a b c j k L h G A T R x m p F fs ds hr ha h₁ hc hs
  obtain ⟨ts,ht,he⟩ := visit_pools G A h _ F ds hr.after ha p hr.assigned
  rw [Nat.add_sub_cancel] at ht
  have hu : Service G A T (x+(moves fs).sum) F.first b L h (F::ds).length p := by
    refine ⟨ts,ht.relax hc le_rfl,?_,?_,?_⟩
    · have ht' := List.Forall₂.length_eq hr.assigned
      rw [ht',←he,List.length_map]
    · rw [he]
      exact Preserves.refl _
    rw [he]
    exact hr.full.last
  exact transfer ((hs.restore hr.free).append (Plan.fixed hu
    (Nat.le_mul_of_pos_right _ (pow_pos h₁ _))) le_rfl) hr.account

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD
