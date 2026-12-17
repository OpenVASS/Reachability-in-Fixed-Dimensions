import Proofs.Upper.RankSelection.Route

/-! At level two, rank at most three on the waiting rows needs
only a test per old visit. Otherwise the stock projection is planar
or is already covered by the positive-line argument. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

theorem line (hj : 1 ≤ j) (sc : Scene G A H L)
    (ht : rankOn (silentSpace H A.waiting) T ≤ 1)
    (hz : ∃ z ∈ silentSpace H A.waiting, Available T z)
    (ho : OfferedList G A a b m) (hp : Ledger.Paid T x m)
    (hl : L ≤ X) (hd : 4*L+2 ≤ X) : Plan G A T x a b m c j X X h := by
  have hs := line_service (h := h) sc.length sc.updates ho hp (silent_offers sc.space ho) ht hz
  have hm := sc.dim
  exact Plan.single (hs.relax hl le_rfl (by omega : 4*d+2 ≤ X)) hj (by omega)

theorem self_store (G : List (Arc d)) (A : Chunk d) : OfferStore G A G A :=
  ⟨fun _ _ _ => Iff.rfl,fun _ _ _ _ t _ ht => ⟨t,ht,rfl⟩⟩

theorem old_visits :
    ∃ f, ∀ {d L a b : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)) (R : ℕ → ℕ),
    Scene G A H L → rankOn H A.waiting ≤ 3 →
    b ≤ A.word.length → OfferedList G A a b m → Ledger.Paid T x m → Monotone R →
    Selects G A T x a b m (fun t => selectionCost f 2 1 ((L+1)+L+L+t)) R (L+1) 1 := by
  obtain ⟨f,hf⟩ := Piece.bounded
  refine ⟨f,?_⟩
  intro d L a b G A H T x m R sc hr hb ho hp hR p q z hw
  obtain ⟨cs,hcs,hn,ht⟩ := pool_components sc.run sc.updates
    (fun _ h => h.length_le.trans sc.length)
  have hab : a ≤ b := by cases ho with
    | nil h => exact h
    | cons h h' => exact h.trans h'
  obtain ⟨ds,hds,hd,_,hs⟩ := ht.slice hcs (Nat.zero_le _) hab (Nat.lt_succ_of_le hb) ho
  have h₁ : ds.length ≤ cs.length := by simpa only [List.length_map] using hs.length_le
  have pool : Pooled G A a b L (L+1) :=
    ⟨ds,hds,h₁.trans (hn.trans (Nat.succ_le_succ sc.length)),hd⟩
  simp only [one_mul]
  exact hf G G A A H T R p q z x m sc.dim le_rfl sc.length le_rfl (self_store ..)
    sc.run sc.entry sc.updates sc.space sc.active le_rfl hr hR hw hb pool ho hp

theorem base : ∃ e f, ∀ c, f ≤ c → Ranked e c 2 := by
  obtain ⟨a,b,g,ha⟩ := planar_interval
  obtain ⟨u,hu⟩ := old_visits
  have hf := elementary_start (id : ℕ → ℕ)
  obtain ⟨v,hv⟩ := ((Bounds.Within.const 4).mul hf).add (.const 2)
  let e := a+g+v+1
  refine ⟨e,b+u,?_⟩
  intro c hc d L i j X h G A H T x m sc V _ hz hd hb ho hx hp hX
  have hl : L ≤ X := (price.base ..).trans hX
  have h₁ : 4*L+2 ≤ X :=
    (show 4*L+2 ≤ elementary v L from hv L).trans
      ((price.pad (by unfold e;omega) le_rfl).trans hX)
  by_cases ht : rankOn V T ≤ 1
  · exact line (by decide) sc ht hz ho hp hl h₁
  by_cases hr : rankOn H A.waiting ≤ 3
  · exact Choice.finish
      (fun R hR => Choice.immediate (hu G A H T x m R sc hr hb ho hp hR) le_rfl
        (fun t => (show 1 ≤ L+1+L+L+t+u by omega).trans (selectionCost.ge ..)))
      le_rfl (by omega) (by omega)
      (fun _ => selectionCost.mono (by omega) le_rfl le_rfl (by omega))
  have h₂ : price a L+L ≤ X :=
    (price.add (price.mono (by omega : a ≤ a+g+v) le_rfl) (price.base ..)).trans hX
  have h₃ : elementary g L ≤ X := (price.pad (by unfold e;omega) le_rfl).trans hX
  have hp' (R : ℕ → ℕ) (hR : Monotone R) := ha G A H T R x m sc.dim sc.length sc.updates sc.space
    sc.run sc.entry sc.active (le_refl 2) (by omega) (by unfold V at *;omega) hz hb ho hx hp hR
  exact Choice.finish (fun R hR => Choice.immediate (hp' R hR) le_rfl
    (fun t => (show 1 ≤ price a L+L+t+b by
      have hd' := (full_on_support (projected_support V T)).1.trans
        (T.card_le_univ.trans (Fintype.card_fin _).le)
      change rankOn V T ≤ d at hd'
      have := sc.dim
      omega).trans (selectionCost.ge ..)))
    le_rfl h₃ (by omega)
    (fun t => selectionCost.mono (by omega) le_rfl le_rfl (Nat.add_le_add_right h₂ t))

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
