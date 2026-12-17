import Proofs.Upper.ReservedQuiet.Restrict

/-! Start with the common alphabet of physical letters contained
in the receiving cone. Its size depends only on the old two
widths and the dimension. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

open Outer hiding price
open Outer.RankSelection

variable {X Y M' L' h' j' g₀ f₀ n' e' c' l' k' : ℕ} {μ ν : ℕ → ℕ}
    {Z' Z₁ Z₂ : Reservation d} {K₀ H₀ : Space d} {hZ : ℝ}
variable {f' g' w' t' : List (Stock d)} {ρ η : ℝ}
variable {s₀ s₁ t₀ t₁ u₀ v₀ : ℕ} {R₀ : ℕ → ℕ}

namespace Reservation

open Alphabet

theorem enlarge_word (g : ℕ) :
    ∃ g', ∀ f, ∃ f', ∀ r c, RestrictedAt r c f g → LongAt r c f' g' := by
  obtain ⟨u,hu⟩ := meet_word
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨g',hg⟩ := ((e.add (e.elementary u)).add e).elementary g
  obtain ⟨v,hv⟩ := (e.add ((((e.add e).add e).add (.const 1)).elementary u)).add e
  refine ⟨g',fun f => ⟨v+f+1,?_⟩⟩
  intro r c hw d L a b P G A H Z T x cs R sc V hs hd hP hab hcs hpool hn hp hz hR p q z hl
  obtain ⟨M,hM,ds,hds,hdp,hdc,heq,hmove⟩ := hu G A Z cs hcs hpool hz.cover
  let X := L+M
  have hL : L ≤ X := Nat.le_add_right ..
  have h' : elementary g (d+M+Z.width) ≤ elementary g' (d+P+Z.width) :=
    (elementary_mono _ (Nat.add_le_add (Nat.add_le_add
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..)) hM) (Nat.le_add_left ..))).trans
      (hg (d+P+Z.width))
  rw [←hmove] at hp hz ⊢
  have hlen : ds.length ≤ X+1 := by rw [heq];exact hn.trans (Nat.succ_le_succ hL)
  obtain ⟨i,l,hwin,ans⟩ := hw G A H Z T x ds R (scene_mono sc hL) (hs.mono hL) hd
    (Nat.le_add_left ..) hab hds hdp hdc hlen hp (hz.mono hL) hR p q z
    ((Nat.add_le_add_left (Scan.width_mono _ (Nat.add_le_add_right h' _)) _).trans hl)
  have h₁ : d+P+Z.width ≤ L+R i+(L+R i)+(L+R i)+1 := by
    have := hz.size.1
    have := sc.dim
    omega
  have h₂ : X+R i ≤ price v (L+R i) :=
    (Nat.add_le_add (Nat.add_le_add (Nat.le_add_right ..) (hM.trans (elementary_mono _ h₁)))
      (Nat.le_add_left ..)).trans ((hv _).trans (price.pad le_rfl le_rfl))
  have he : price f (X+R i) ≤ price (v+f+1) (L+R i) := price.nested le_rfl h₂
  rw [one_mul] at ans
  exact ⟨i,l,hwin,ans.relax le_rfl he he le_rfl⟩

theorem from_quiet : FromQuiet := by
  rintro ⟨g,hg⟩
  obtain ⟨s,w,hs⟩ := restrict_step g
  obtain ⟨t,ht⟩ := enlarge_word s
  refine ⟨t,?_⟩
  intro e
  obtain ⟨f,c₀,hf⟩ := hg e w
  obtain ⟨f',hf'⟩ := hs e f
  obtain ⟨f'',hf''⟩ := ht f'
  exact ⟨f'',c₀,fun r c hr hc ih => hf'' r c (hf' r c hr ih (hf r c hr hc ih))⟩

end Reservation

end VASS.Ordinary.Raw.Terminal.Redemption

namespace VASS.Ordinary

open Raw.Terminal.Redemption

theorem even_from_quiet : EvenFromQuiet :=
  fun h => even_from_reserved (from_word_step (Reservation.from_quiet h))

end VASS.Ordinary
