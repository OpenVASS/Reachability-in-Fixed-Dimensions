import Proofs.Upper.LowGroups.Fill

namespace VASS.Ordinary.Travel

variable {d p L H B n q r k T : ℕ} {G u v w t z y : List (Arc d)}
  {S : Finset (Fin d)} {x : Row d} {D : Lift d} {J : Type}

namespace Pricing

variable {Q : Query d J} {A : J → Arc d → ℤ}
  {bs cs zs : List (List (Arc d))}

theorem choose_sources {α β : Type} {as : List α} {bs : List β} {f : α → β}
    (h : bs ⊆ as.map f) : ∃ cs : List α, cs ⊆ as ∧ cs.map f = bs := by
  induction bs with
  | nil => exact ⟨[],List.nil_subset _,rfl⟩
  | cons b bs ih =>
    obtain ⟨hb,ht⟩ := List.cons_subset.mp h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    obtain ⟨cs,hc,rfl⟩ := ih ht
    exact ⟨a::cs,List.cons_subset.mpr ⟨ha,hc⟩,rfl⟩

theorem reading_map (a : Arc d → ℤ) (f : Arc d → Arc d) (u : List (Arc d)) :
    reading a (u.map f) = reading (a ∘ f) u := by rw [reading,reading,List.map_map]

theorem WeakBlock.project (h : Tracks D G p w S x)
    (hb : WeakBlock D.graph S (fun j => A j ∘ relabel D.control) B u) :
    WeakBlock G S A B (u.map (relabel D.control)) := by
  have he := relabel_block D.control hb.toBlock
  refine ⟨{ he with sub := ?_ },by simp [hb.nonempty],?_⟩
  · intro a ha
    obtain ⟨e,hm,rfl⟩ := List.mem_map.mp (he.sub ha)
    exact h.projects _ hm
  · intro j
    rw [reading_map]
    exact hb.tests j

theorem WeakBlock.subsum (h : ∀ b ∈ bs, WeakBlock G S A B b)
    (hz : zs ⊆ bs) (hl : zs.flatten.length ≤ T) : Block G S T zs.flatten := by
  have e := block_flatten (bs := zs) (fun _ hb => (h _ (hz hb)).toBlock)
  exact { e with length := hl }

theorem WeakBlock.pos (h : ∀ b ∈ bs, WeakBlock G S A B b)
    (hz : zs ⊆ bs) (j : J) : 0 ≤ reading (A j) zs.flatten := by
  induction zs with
  | nil => simp
  | cons b zs ih =>
    obtain ⟨hb,ht⟩ := List.cons_subset.mp hz
    rw [List.flatten_cons,reading_append]
    exact add_nonneg ((h _ hb).tests j) (ih ht)

theorem buffer_pos (d L H T r : ℕ) : 1 ≤ buffer d L H T r :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

end Pricing

end VASS.Ordinary.Travel
