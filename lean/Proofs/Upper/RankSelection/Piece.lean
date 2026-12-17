import Proofs.Upper.RankSelection.Word

/-! At the larger of the two possible sums, test one original
component, then use the labelled word on the stored interval. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

theorem slot_size (w u : ℕ) :
    ∃ f, 1 ≤ f ∧ ∀ d L B B' Z, d ≤ L → B ≤ B' → Z ≤ (B+1)*elementary u L →
      L + visitCap d L L ≤ price f (L+B') ∧
      price w (L+Z+elementary u L+B') ≤ price f (L+B') := by
  obtain ⟨v,hv⟩ := visit_cones
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨b,hb⟩ := ((e.add e).elementary v).add
    (((e.add ((e.add (.const 1)).mul (e.elementary u))).add (e.elementary u)).add e)
  refine ⟨b+w+1,Nat.succ_pos _,?_⟩
  intro d L B B' Z hd h hZ
  let X := L+B'
  have hl : L ≤ X := Nat.le_add_right ..
  have hB : B' ≤ X := Nat.le_add_left ..
  have h₁ : L + visitCap d L L ≤ elementary v (X+X) :=
    ((Nat.add_le_add_right (Nat.le_add_left ..) _).trans (hv d L).2.1).trans
      (elementary_mono _ (Nat.add_le_add (hd.trans hl) hl))
  have h₂ : Z ≤ (X+1)*elementary u X :=
    hZ.trans (Nat.mul_le_mul (Nat.succ_le_succ (h.trans hB)) (elementary_mono _ hl))
  have bound : L+visitCap d L L+(L+Z+elementary u L+B') ≤ price b X :=
    (Nat.add_le_add h₁ (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add hl h₂) (elementary_mono _ hl)) hB)).trans
        ((hb X).trans (price.pad le_rfl le_rfl))
  exact ⟨(Nat.le_add_right ..).trans (bound.trans (price.mono (by omega) le_rfl)),
    price.nested le_rfl ((Nat.le_add_left ..).trans bound)⟩

theorem one_slot :
    ∃ g, ∀ e, ∃ f, ∀ {d r c L a b : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)) (R : ℕ → ℕ),
    3 ≤ r → Ranked e c (r-1) → Scene G A H L →
    let V := silentSpace H A.waiting
    SmallKernel V L → (∃ z ∈ V, Available T z) →
    0 < rankOn V T → rankOn H A.waiting + rankOn V T ≤ 2*r+2 →
    OnSlot G A a b → OfferedList G A a b m → x ∈ V → Ledger.Paid T x m → Monotone R →
    Choice G A T x a b m c (r-1) (fun B => price f (L+B)) R (elementary g L) 1 := by
  obtain ⟨u,hu⟩ := strip_cells
  obtain ⟨g,hg⟩ := simple_letters
  obtain ⟨k,hk⟩ := Piece.count g u
  refine ⟨k,?_⟩
  intro e
  obtain ⟨w,_,hw⟩ := word e
  obtain ⟨f,hf,hcost⟩ := slot_size w u
  refine ⟨f,?_⟩
  intro d r c L a b G A H T x m R hr ih sc V hs hz ht hd hslot ho hx hp hR p q z hlen
  obtain ⟨i,hi,hlen⟩ := Piece.bisect (hk L) hlen
  by_cases hit : AllRaised G A (R i) b
  · have hcap := (hcost d L 0 (R p) 0 sc.dim (Nat.zero_le _) (Nat.zero_le _)).1
    have hm : 1 ≤ price f (L+R p) :=
      (show 1 ≤ L+R p+f by omega).trans (selectionCost.ge ..)
    refine ⟨p,i,hi,?_⟩
    rw [one_mul]
    exact Plan.single (Piece.success sc.length sc.updates hslot ho hp hit hcap hm) (by omega) hm
  unfold AllRaised at hit
  push Not at hit
  obtain ⟨j,hj,hj'⟩ := hit
  obtain ⟨B,K,C,o,_,hsize,hpool⟩ := hu G A H j sc.dim sc.length sc.updates sc.space sc.active
    hslot (Unraised.mem.mpr ⟨hj,hj'⟩)
  let Z := L+K.length+elementary u L
  let U := silentSpace H {j}
  let l := max (elementary g L+1) (elementary u L)
  have hL : L ≤ Z := by unfold Z;omega
  have sc' := sc.store o hL (by unfold Z;omega)
  have hab : a ≤ b := by cases ho with
    | nil h => exact h
    | cons h h' => exact h.trans h'
  have hc' := o.count.ge
  have help : Choice K C T x a b m c (r-1) (fun B => price w (Z+B)) R l 1 := by
    suffices ∃ P n, P ≤ Z ∧ n ≤ Z+1 ∧ Pooled K C a b P n ∧
        (Alphabet.testCost d 0 (Fintype.card (Letter d P)) ≤ l ∨ n ≤ l) by
      obtain ⟨P,n,hP,hn,⟨cs,hcs,hn',hp'⟩,hk'⟩ := this
      obtain ⟨ds,hds,_,he,hsub⟩ := hp'.slice hcs le_rfl hab (Nat.lt_succ_self _)
        ((o.lists hc').mp ho)
      have nd : ds.length ≤ cs.length := by simpa only [List.length_map] using hsub.length_le
      rw [←he] at hp ⊢
      apply hw K C U T x ds R hr ih sc' hP _ _ _ _ hab hds (nd.trans (hn'.trans hn)) _
        hp hR (hk'.imp_right fun h => nd.trans (hn'.trans h))
      · rw [o.silent];exact hs.mono hL
      · rw [o.silent];exact hz
      · rw [o.silent];exact ht
      · rw [o.silent];have := o.projected;unfold V at hd;unfold U;omega
      rw [o.silent];exact hx
    rcases hpool with h|h
    · exact ⟨L,_,hL,by unfold Z;omega,h,
        .inl ((hg d L L sc.dim le_rfl).trans (le_max_left ..))⟩
    exact ⟨L+K.length,_,by unfold Z;omega,by unfold Z;omega,h,.inr (le_max_right ..)⟩
  obtain ⟨i',j',⟨h₁,h₂,h₃⟩,ans⟩ := help i q z hlen
  have hm := (hcost d L (R i) (R i') K.length sc.dim (hR h₁) hsize).2
  refine ⟨i',j',⟨((Nat.le_add_right ..).trans hi.2.2).trans h₁,h₂,h₃⟩,?_⟩
  exact (ans.lift o.toOfferStore hc').relax le_rfl (Nat.mul_le_mul_left _ hm) hm le_rfl

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
