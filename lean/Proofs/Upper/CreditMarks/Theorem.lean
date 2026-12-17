import Proofs.Upper.CreditMarks.Assign

/-! With floors on every full-rank subset the small tests
must lose rank. Only a loss of one with positive credit
requires a mark. Singles can omit all tests. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Greedy.Marks

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {Ω : Finset (Letter d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}

theorem mark_piece (hb : B.Valid d C N U₀ H₀) (hδ : 0 ≤ δ) (hq : 2 ≤ rankOn V T)
    (hp : Ledger.Paid T Y.entry Y.item.moves)
    (hf : RankFloor V T Y.entry Y.item.moves H₀)
    (hs : ShortPiece T (B.high (d+1)) Y.item.moves)
    (hd : ∃ A ∈ funds, Qualifies V x Y.item A.visit) :
    Financed V T x funds δ L Y.entry Y.item ∨ (active V T x B Finset.univ Y).Nonempty := by
  rcases hs with hs|⟨v,he⟩
  · obtain ⟨j,hj,R,hr,hm,hu,hg⟩ := opening_band _ _ _ _ _ _ hb
      (hf T (Finset.Subset.refl _) rfl).start hs
    have hlt := hb.rank_drop hr.1 hm hf
    by_cases hh : rankOn V R + 2 ≤ rankOn V T
    · exact .inl ⟨R,hr.1,hg,.inl hh⟩
    obtain ⟨b,hb'⟩ := Rating.exists_rating V T R x Y.item
    rcases hb'.nonneg.eq_or_lt with he|he
    · obtain ⟨A,hA,ha⟩ := hd
      subst b
      refine .inl ⟨R,hr.1,hg,.inr ⟨hlt,A,hA,0,1,ha,hb',zero_lt_one,le_rfl,?_,?_⟩⟩
      · simp
      intro i _
      rw [mul_zero]
      exact mul_nonneg hδ (A.nonneg i)
    obtain ⟨S,hS,rfl,hn⟩ := hb'.witness he
    let τ : Kind d P := (R,⟨j,Nat.lt_succ_of_le hj⟩,S,mark V x Y.item)
    exact .inr ⟨τ,mem_active.mpr ⟨Finset.mem_univ _,
      hr.1,show rankOn V R + 1 = rankOn V T by omega,hm,hu,hg,hS,hb',he,hn,rfl⟩⟩
  left
  refine ⟨∅,Finset.empty_subset _,?_,.inl (by rw [rank_empty];exact hq)⟩
  rw [Finset.sdiff_empty,he]
  rw [he] at hp
  exact hp.isolated

theorem credit_marks : CreditMarks := by
  intro d P L C N V T x B funds δ U H w hb hδ hq hr hp hf hs Y hY
  obtain ⟨ht,hd⟩ := hs Y.item (List.mem_map_of_mem hY)
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hY
  have he := hr u Y v rfl
  simp only [trail,List.map_append,List.map_cons,moves_append,moves_cons] at hp hf
  apply mark_piece hb hδ hq _ _ ht hd
  · rw [he]
    exact hp.last.first
  intro R hR hrk
  rw [he]
  exact first_floor (hf R hR hrk).last

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
