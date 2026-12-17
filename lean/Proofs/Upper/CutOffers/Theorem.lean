import Proofs.Upper.CutOffers.Fill

/-! The allowed changes of a visit survive replacing its
offers by one offer per cut. The new word only samples
prefix sums of the initial word. -/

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

theorem cut_divide : CutDivide := by
  intro d P a b G A F p q hv hp ha hb ht hn
  obtain ⟨i,hi,hq⟩ := ht.divide
  have h₀ := List.length_pos_iff.mpr hn
  have h₁ := hi.length
  have h₂ := hq.le
  have h₃ : i-1 ≤ F.last := by omega
  have h₄ : a ≤ i-1 := by omega
  obtain ⟨he,hpo⟩ := hp.crop hv ha h₄ h₃ (hi.offered le_rfl (by omega) h₄)
  have h₅ : i-1+1 = i := by omega
  refine ⟨⟨a,i-1,F.letter,p⟩,he,hpo,?_,rfl,rfl,rfl,?_⟩
  · change AtCuts G A a (i-1+1) p
    rwa [h₅]
  change AtCuts G A (i-1+1) b q
  rwa [h₅]

theorem cut_offers : CutOffers := by
  intro d P a b G A cs hr hv hp
  induction hv with
  | nil =>
    exact ⟨[],.nil _,.nil,.nil,by simp,.nil,.nil⟩
  | @cons F b cs hF _ ih =>
    obtain ⟨ds,hd,hpo,ha,hc,ht,hb⟩ := ih hp.drop
    obtain ⟨q,hq,he⟩ := AtCuts.fill hr hF.source hF.order
    obtain ⟨hv,hv'⟩ := (hp F List.mem_cons_self).crop hF le_rfl hF.order le_rfl
      (hq.offered le_rfl le_rfl hF.order)
    have hb' : Budget F.letter F.moves q :=
      change_budget he.preserves (budget_iff.mpr le_rfl)
    let E : Visit d P := ⟨F.first,F.last,F.letter,q⟩
    refine ⟨E::ds,.cons hv hd,.cons hv' hpo,.cons ⟨rfl,rfl,rfl⟩ ha,?_,
      he.append ht,.cons hb' hb⟩
    intro Y hY
    rcases List.mem_cons.mp hY with rfl|hY
    · exact hq
    exact hc Y hY

theorem cut_floor (h : Coarsens p q) (hf : Ledger.Floor T x p γ) :
    Ledger.Floor T x q γ := by
  intro u hu
  obtain ⟨v,hv,he⟩ := h.cut hu
  rw [he]
  exact hf _ hv

theorem cut_rank_floor (h : Coarsens p q) (hf : RankFloor V T x p γ) :
    RankFloor V T x q γ :=
  fun _ hs hr => cut_floor h (hf _ hs hr)

theorem cut_roof (h : Coarsens p q) (hf : Roof T x p γ) : Roof T x q γ := by
  intro u hu
  obtain ⟨v,hv,he⟩ := h.cut hu
  rw [he]
  exact hf _ hv

theorem cut_travel (h : Coarsens p q) (T : Finset (Fin d)) :
    travel T q ≤ travel T p := mass_le fun i _ => h.cost i

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
