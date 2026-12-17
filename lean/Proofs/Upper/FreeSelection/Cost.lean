import Statements.FreeSelection
import Proofs.Upper.VisitWord.Theorem
import Proofs.Upper.StockLedger.Theorem
import Proofs.Upper.CompleteSections.Theorem
import Proofs.Upper.SelectionCrossing.Miss

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {J : Journey d} {P : ℕ} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}
variable {n j : ℕ} {m₀ m₁ m₂ m₃ : List (Stock d)} {α₀ v₀ v₁ : Stock d}

variable {C D' : Visit d L} {cs ds us vs : List (Visit d L)}
    {js : List (Journey d)} {bs : List (Arc d)}
variable {R μ : ℕ → ℕ} {Ω Ω' : Finset (Letter d L)}

open Budget Function

theorem selectionCost.product (hr : 2 ≤ r) (hn : n ≤ X+c) :
    n * selectionCost c r 1 X ≤ selectionCost (c+1) r 1 X := by
  have hn' := hn.trans (selectionCost.ge c r 1 X)
  apply ((F_two_mul hn' le_rfl).trans (F_index hr _)).trans
  unfold selectionCost
  rw [Nat.mul_one,Nat.mul_one,iterate_succ_apply']
  exact F_mono _ (iter_both le_rfl le_rfl (by omega))

theorem VisitTest.create :
    ∃ c, 1 ≤ c ∧ ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (A : Chunk d) (L P s r : ℕ),
      d ≤ L → P ≤ L → G.length ≤ L → BoundUpdates G P → cycleSpace G ≤ H →
      Run G A.start A.word A.finish → (∀ i ∈ A.waiting, A.start.stock i ≤ s) →
      Responsive A.waiting H → rankOn H A.waiting ≤ r+1 → 2 ≤ r →
      VisitTest G A P (fun B => selectionCost c r 1 (L+s+B)) := by
  obtain ⟨a,ha⟩ := failed_selection
  obtain ⟨b,hb⟩ := visit_cones
  let c := a+b+1
  refine ⟨c,Nat.succ_pos _,?_⟩
  intro d G H A L P s r hd hp hl hv hg hw hs hi hk hr
  refine ⟨fun _ _ he => selectionCost.mono le_rfl le_rfl le_rfl
    (Nat.add_le_add_left he _),?_,?_,?_⟩
  · intro B
    have h := (hb d P).2.1
    have h' : P + visitCap d P P ≤ elementary b (d+P) :=
      (Nat.add_le_add_right (Nat.le_add_left ..) _).trans h
    exact h'.trans ((selectionCost.pad hr le_rfl (le_refl b)).trans
      ((selectionCost.doubled hr (by omega : d+P ≤ (L+s+B)+(L+s+B))).trans
        (selectionCost.mono (by unfold c;omega) le_rfl le_rfl le_rfl)))
  · intro B
    exact (show 1 ≤ L+s+B+c by unfold c; omega).trans (selectionCost.ge ..)
  intro B k hle hf l u T h₁ h₂ m hm
  unfold AllRaised at hf
  push Not at hf
  obtain ⟨i,hW,hF⟩ := hf
  have hR := hi.rank hW (Unraised.mem.mpr ⟨hW,hF⟩)
  obtain ⟨t,ht,hn,hc,_⟩ := ha G H A L s B r T k hd hl
    (fun _ h i => (hv _ h i).trans hp) hg hw hs hr hle (by omega) l u h₁ h₂ m hm
  have hc' : selectionCost a r 1 (L+s+B) ≤ selectionCost c r 1 (L+s+B) :=
    selectionCost.mono (by unfold c;omega) le_rfl le_rfl le_rfl
  exact ⟨t,ht.relax hc' le_rfl,hn.trans hc',hc⟩

end VASS.Ordinary.Raw.Terminal
