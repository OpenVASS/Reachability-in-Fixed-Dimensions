import Proofs.Upper.RankSelection.Store

/-! Each stock fragment begins at the old entrance to that fragment.
After solving it on a strict rank subset, restore all omitted tests
before composing it with the next fragment. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

theorem omissions (hr : 3 ≤ r) (ih : Ranked e c (r-1)) (sc : Scene G A H L)
    (hs : SmallKernel (silentSpace H A.waiting) L)
    (hz : ∃ z ∈ silentSpace H A.waiting, Available T z)
    (hd : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*r+1)
    (he : RankEases (silentSpace H A.waiting) T x m n)
    (hb : b ≤ A.word.length) (ho : OfferedList G A a b m) (hp : Ledger.Paid T x m) :
    Plan G A T x a b m c (r-1) (n*price e L) (price e L) h := by
  induction he generalizing a with
  | nil x _ =>
    cases ho with
    | nil hab => exact NestedWindows.fixed stable (Service.nil hab (fun _ hi => hp.start hi))
  | @cons x m₁ m₂ n D _ hd' hk hx _ hf hp' _ next =>
    obtain ⟨i,_,hi,h₁,h₂⟩ := offered_split ho
    obtain ⟨v,hv,hv'⟩ := hz
    have h₃ := ih (X := price e L) (h := h) G A H D x m₁ sc hs
      ⟨v,hv,hv'.1,fun _ h => hv'.2 _ (hd'.1 h)⟩ (by omega) (hi.trans hb) h₁ hx hp' le_rfl
    rw [Nat.succ_mul,Nat.add_comm (n*price e L)]
    exact (h₃.restore hf).append (next h₂ hp.last) le_rfl

theorem floor_plan (e w : ℕ) :
    ∃ f, ∀ {d r c L a b M h : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)) (α : ℝ),
    3 ≤ r → Ranked e c (r-1) → Scene G A H L →
    let V := silentSpace H A.waiting
    SmallKernel V L → (∃ z ∈ V, Available T z) →
    0 < rankOn V T → rankOn H A.waiting + rankOn V T ≤ 2*r+1 →
    b ≤ A.word.length → OfferedList G A a b m → x ∈ V → Ledger.Paid T x m →
    0 ≤ α → Ledger.Floor T x m α → travel T m ≤ (price w L : ℝ)*α →
    price f L ≤ M → Plan G A T x a b m c (r-1) M M h := by
  obtain ⟨j,hj⟩ := rank_omit
  obtain ⟨u,_,hu⟩ := Piece.floor_cost 0 w j 0
  refine ⟨u+e+1,?_⟩
  intro d r c L a b M h G A H T x m α hr ih sc V hs hz ht hd hb ho hx hp hα hf hv hM
  have hm : ∀ y ∈ m, y ∈ V := silent_offers sc.space ho
  have hn : ∃ n ≤ Piece.drops j d L (price w L), RankEases V T x m n := by
    obtain ⟨H₀,W,h₀,h₁⟩ := hs
    rw [h₁] at hm hx ht ⊢
    exact hj H₀ W T x m α _ h₀ ht hx hm hα hp hf hv
  obtain ⟨n,hn,he⟩ := hn
  have h₁ : n ≤ price (u+e) L :=
    (hn.trans (hu d L sc.dim).1).trans (price.mono (Nat.le_add_right ..) le_rfl)
  have h₂ : price e L ≤ price (u+e) L := price.mono (Nat.le_add_left ..) le_rfl
  exact (omissions hr ih sc hs hz hd he hb ho hp).relax le_rfl
    ((price.mul h₁ h₂).trans hM)
    (h₂.trans ((price.mono (Nat.le_succ _) le_rfl).trans hM)) le_rfl

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
