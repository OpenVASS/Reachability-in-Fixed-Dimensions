import Proofs.Upper.FailedSelection.Lists
import Proofs.Upper.FailedSelection.Groups

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}
variable {n j : ℕ} {m₀ m₁ m₂ m₃ : List (Stock d)} {α₀ v₀ v₁ : Stock d}

namespace Private

theorem last_label (τ : ℕ → Fin N) (ha : a ≤ b) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ τ a = τ k ∧ ∀ j, k < j → j ≤ b → τ j ≠ τ a := by
  let S := (Finset.Icc a b).filter (fun k => τ a = τ k)
  have hs : S.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,ha⟩,rfl⟩⟩
  obtain ⟨h,he⟩ := Finset.mem_filter.mp (S.max'_mem hs)
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp h
  refine ⟨_,h₁,h₂,he,fun j hj hj' e => hj.not_ge (S.le_max' _ ?_)⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h₁.trans hj.le,hj'⟩,e.symm⟩

theorem combine (τ : ℕ → Fin N) (S : Finset (Fin N))
    (h : ∀ a b, a ≤ b → b ≤ n → τ a = τ b →
      ∀ v, Conic (fun v => ∃ k, a ≤ k ∧ k ≤ b ∧ OfferedAt G A k v) v →
        PermitsMove G A M T b v)
    (ha : a ≤ b) (hb : b ≤ n) (hs : ∀ k, a ≤ k → k ≤ b → τ k ∈ S)
    (ho : OfferedList G A a b m₀) :
    ∃ t, AtPeaks G A M T a b t ∧ t.length ≤ S.card ∧ Coarsens m₀ (t.map Site.move) := by
  induction S using Finset.strongInductionOn generalizing a m₀ with
  | _ S ih =>
    have hi := hs a le_rfl ha
    have he : S.erase (τ a) ⊂ S := Finset.erase_ssubset hi
    have hc := Finset.card_lt_card he
    obtain ⟨k,h₁,h₂,h₃,h₄⟩ := last_label τ ha
    rcases h₂.eq_or_lt with rfl|hk
    · obtain ⟨Y,hY,hy⟩ := h _ _ h₁ hb h₃ _ ho.aggregate
      refine ⟨[Y],.cons h₁ le_rfl hY (.nil le_rfl),?_,?_⟩
      · rw [List.length_singleton];omega
      rw [List.map_singleton,hy]
      exact .single _
    obtain ⟨u,v,rfl,hu,hv⟩ := ho.divide h₁ hk
    obtain ⟨Y,hY,hy⟩ := h _ _ h₁ (hk.le.trans hb) h₃ _ hu.aggregate
    have hh (j) (hj : k+1 ≤ j) (hj' : j ≤ b) : τ j ∈ S.erase (τ a) :=
      Finset.mem_erase.mpr ⟨h₄ j hj hj',hs j (by omega) hj'⟩
    obtain ⟨t,ht,hn,hg⟩ := ih _ he hk hh hv
    refine ⟨Y::t,.cons h₁ hk.le hY (ht.sub (Nat.le_succ _) le_rfl),?_,?_⟩
    · rw [List.length_cons];omega
    rw [List.map_cons,hy]
    exact .cons hg

end Private
end VASS.Ordinary.Raw.Terminal
