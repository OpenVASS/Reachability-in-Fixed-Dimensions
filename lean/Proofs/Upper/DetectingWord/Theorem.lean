import Proofs.Upper.DetectingWord.Cost

/-! Restrict to a small scene at the first word. If a stock
direction is lost, the immediate ordinary rule applies. Otherwise
the detecting word induction gives an elementary number of tests. -/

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

theorem detecting_word : DetectingWord := by
  intro s
  obtain ⟨g,hg⟩ := detecting_induction s
  obtain ⟨g',hg'⟩ := detecting_prices.1 g
  refine ⟨g'+s,?_⟩
  intro e u
  obtain ⟨f,hf⟩ := hg e u
  obtain ⟨f',hf'⟩ := detecting_prices.2 f
  obtain ⟨v,_,hv,_⟩ := first_size (f'+u) 0
  refine ⟨v,?_⟩
  intro r c hr ih hlong d L a b P G A H T x cs R sc hcrit hP hab hcs hpool hn hp hR p q z hw
  obtain ⟨hs,hd,_,hT,_⟩ := hcrit
  obtain ⟨V,hV,sc',he,hsm⟩ := smaller_scene sc
  have hsub : silentSpace V A.waiting ≤ silentSpace H A.waiting := fun _ h => ⟨hV h.1,h.2⟩
  have ht : Supported T (silentSpace V A.waiting) := fun v h => hs v (hsub h)
  have h₁ : rankOn V A.waiting + rankOn (silentSpace V A.waiting) T ≤ 2*r := by
    rw [rank_supported ht,he,←hd]
    exact Nat.add_le_add_left (dim_le hsub) _
  have h₂ : L ≤ L+L*L := Nat.le_add_right ..
  by_cases hq : 2 ≤ rankOn (silentSpace V A.waiting) T
  · have h₃ : testsAt d P g d ≤ elementary (g'+s) (d+P) :=
      (hg' d P).trans (Budget.elementary_index (Nat.le_add_right ..) _)
    obtain ⟨i,l,h₄,ans⟩ := hf r c hr ih hlong (n := d) G A V T x cs R sc' hsm
      (detects_of_supported ht) hq (by simpa using Finset.card_le_univ T) h₁
      (hP.trans h₂) hab hcs hpool (hn.trans (Nat.succ_le_succ h₂)) hp hR p q z
      ((Nat.add_le_add_left (Scan.width_mono _ (Nat.add_le_add_right h₃ z)) _).trans hw)
    rw [one_mul] at ans
    have h₅ := (hf' d P _ (R i) sc'.dim (hP.trans h₂)).trans
      ((price.mono (Nat.le_add_right ..) le_rfl).trans (hv L _))
    exact ⟨i,l,h₄,ans.relax le_rfl h₅ h₅ le_rfl⟩
  have h₃ : After r (rankOn V A.waiting) (silentSpace V A.waiting) T := by
    unfold After
    omega
  have h₄ : elementary s (d+P) ≤ elementary (g'+s) (d+P) :=
    Budget.elementary_index (Nat.le_add_left ..) _
  obtain ⟨i,l,h₅,ans⟩ := hlong G A V T x cs R sc' h₃ (hP.trans h₂) hab hcs hpool
    (hn.trans (Nat.succ_le_succ h₂)) hp hR p q z
    ((Nat.add_le_add_left (Scan.width_mono _ (Nat.add_le_add_right h₄ z)) _).trans hw)
  have h₆ := (price.mono (Nat.le_add_left u f') le_rfl).trans (hv L (R i))
  exact ⟨i,l,h₅,ans.relax le_rfl h₆ h₆ le_rfl⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Outer.RankSelection

theorem Joint.raise {e c b j : ℕ} (hj : Joint e c j) (hc : c ≤ b) : Joint e b j := by
  constructor
  · intro d L a l X h G A H T x m sc hd hl ho hp hX
    exact (hj.1 (h := h) G A H T x m sc hd hl ho hp hX).relax hc le_rfl le_rfl le_rfl
  intro d L a l X h G A H Z T x m sc V hs hd hl ho hp hz hX
  exact (hj.2 (h := h) G A H Z T x m sc hs hd hl ho hp hz hX).relax hc le_rfl le_rfl le_rfl

theorem long_from_rules : LongFromRules := by
  rintro ⟨e,c,hj⟩
  obtain ⟨s,hs⟩ := plain_word
  obtain ⟨u,c₀,hu⟩ := hs e
  obtain ⟨g,hg⟩ := RD.detecting_word s
  obtain ⟨f,hf⟩ := hg e u
  refine ⟨c+c₀,f,g,?_⟩
  intro r hr
  have ih := (hj (r-1) (by omega)).raise (Nat.le_add_right c c₀)
  intro d L a b P G
  exact hf _ _ hr ih (hu _ _ hr (Nat.le_add_left ..) ih) G

end VASS.Ordinary.Raw.Terminal.Redemption.Plain

namespace VASS.Ordinary

theorem even_from_rules : EvenFromRules :=
  fun h => even_from_long (Raw.Terminal.Redemption.Plain.long_from_rules h)

end VASS.Ordinary
