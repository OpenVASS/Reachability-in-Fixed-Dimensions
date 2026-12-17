import Proofs.Upper.SparePayment.Regroup
import Proofs.Upper.SparePayment.Pieces

/-! Return to the component visits before asking for selection on the smaller tests. The shorter intervals need no extra scale tests. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
    {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
    {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
    {m : List (Stock d)} {α : Stock d} {v : Stock d}

open Retain Redemption Linear.Ledger

variable {a b t' j D M X N : ℕ} {T : Finset (Fin d)}
    {cs ds us vs : List (Visit d P)} {V' : Visit d P} {x' : Stock d}

theorem regroup_quiet {X : ℕ} (hc : SpareRate c) (hg : cycleSpace G ≤ H)
    (hs : SmallSpace H L) (ht : 0 < rankOn (silentSpace H C.waiting) T)
    (hr : Run G C.start C.word C.finish) (ha : Alphabet G P)
    (hl : G.length ≤ L) (hk : 1 ≤ X)
    (hv : Visits G C a b cs) (hab : a < b) (hcs : cs.length ≤ L+1)
    (hx : x' ∈ silentSpace H C.waiting) (hp : Ledger.Paid T x' (moves cs))
    (hq : Quiet T (L+1) X D x' cs)
    (hn : travelFactor d (L+1) X D ≤ M)
    (hw : ∀ t : ℕ, 1 ≤ t → 2*((elementary c (d+L)+1)*t)*travelFactor d (L+1) X D+1 ≤ M*t) :
    ∃ ds : List (Visit d P), Visits G C a b ds ∧ PoolsAt G C ds ∧ ds.length ≤ L+1 ∧
      moves ds = moves cs ∧ Ledger.Paid T x' (moves ds) ∧
      SpareBudget (silentSpace H C.waiting) T M x' ds := by
  have h₀ := hq.control hp hk hcs
  obtain ⟨ds,hds,hd,hlen,he⟩ := regroup hl hr ha hv hab
  rw [← he] at h₀ hp
  exact ⟨ds,hds,hd,hlen,he,hp,spare_budget hc hg hs ht hds hx hp h₀ hn hw⟩

theorem quiet_of_spare (hr : 3 ≤ r) (hu : UniformRetention) (hw : SparePayment d r) :
    QuietPayment d r := by
  obtain ⟨u,hu,hK⟩ := hu
  obtain ⟨j,hj⟩ := spare_omit
  obtain ⟨v,_,test⟩ := VisitTest.create
  intro b c
  obtain ⟨a,ha,hcap⟩ := spare_cost u c j v
  obtain ⟨f,g,h⟩ := hw b a
  refine ⟨f+1+1,g,?_⟩
  intro G H J C n L P s h₀ U hd hp hd' hp' hl hg hm hJ hresp h₂ hs late T
  let K := selectionCost u 3 1 L
  have hk : 1 ≤ K := (show 1 ≤ L+u by omega).trans (selectionCost.ge ..)
  have ht : VisitTest G C P (fun w => selectionCost a r 1 (L+s+w)) := by
    apply Alphabet.relax_test (test G H C L P s r hd' hp' hl late.letters.1 hg
      late.good.run late.good.entry (fun _ he => hresp _ (late.waiting he)) late.projected.le h₂)
    · exact fun _ _ he => selectionCost.mono le_rfl le_rfl le_rfl (Nat.add_le_add_left he _)
    exact fun w => selectionCost.mono ha le_rfl le_rfl le_rfl
  have bound : BoundUpdates G L := fun z hz i => (late.letters.1 z hz i).trans hp'
  have hret := fun D => hK G C D P L hd' hp' hl bound
  refine ⟨K,hk,hret T,?_⟩
  intro R p q hR hi hj' D e μ i l x cs hv hn hx hpay hquiet
  by_cases hcs : cs = []
  · subst cs
    cases hv
    exact Alphabet.Ask.nil (fun _ hd => hpay.start hd)
  obtain ⟨h₃,h₄,h₅⟩ := hcap d P L hd' hp'
  have ht' : 0 < rankOn (silentSpace H C.waiting) T := by
    rw [rank_supported late.support,late.silent]
    decide
  obtain ⟨ds,hds,hpools,hh,he,hpay',hb⟩ :=
    regroup_quiet (c:=j) hj hg hm ht' late.good.run late.letters hl hk hv
      (hv.nonnil hcs) hn hx hpay hquiet h₄ h₅
  have ask := h G H J C n L P s h₀ U K hd hp hd' hp' hl hg hm hJ hresp hr hs late hk
    h₃ hret ht R p q hR hi hj' i l x ds hds hpools hh hx hpay' hb
  have h' := ask.widen (ν:=fun w => selectionCost (f+1) r e (L+s+w))
    (fun _ => selectionCost.mono (Nat.le_succ f) le_rfl le_rfl le_rfl)
  exact h'.regroup h₂ (Nat.succ_pos _) (Nat.succ_pos _) hh he hcs

end VASS.Ordinary.Raw.Terminal.Outer
