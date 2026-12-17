import Statements.AffineBase
import Proofs.Upper.PositiveReply.Theorem

/-! On each test that actually changes, some prefix has positive
stock. Take a sum of these stocks. This gives the signs needed by
the planar argument after adjoining just the opening vector. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}
variable {i₀ : Fin d} {Z : Space d}

noncomputable def changing (T : Finset (Fin d)) (m : List (Stock d)) : Finset (Fin d) := by
  classical
  exact T.filter fun i => ∃ v ∈ m, v i ≠ 0

theorem changes_iff : i₀ ∈ changing T m ↔ i₀ ∈ T ∧ ∃ v ∈ m, v i₀ ≠ 0 :=
  Finset.mem_filter

theorem idle_row (hi : ∀ v ∈ m, v i₀ = 0) : expense m i₀ = 0 ∧ m.sum i₀ = 0 := by
  induction m with
  | nil => simp
  | cons v m ih =>
    obtain ⟨ha,hb⟩ := ih (fun _ h => hi _ (List.mem_cons_of_mem _ h))
    simp [expense_cons,Linear.Selection.variation,hi _ (List.mem_cons_self ..),ha,hb]

theorem idle_paid (hp : Ledger.Paid T x m) : FreeOrder (T \ changing T m) x m := by
  intro i hi
  obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨ha,hb⟩ := idle_row (m := m) (i₀ := i) (fun v hv =>
    by_contra fun h => hn (changes_iff.mpr ⟨ht,v,hv,h⟩))
  rw [ha,hb,sub_zero]
  exact mul_nonneg (by norm_num) (hp.start ht)

theorem high_cut (hi : i₀ ∈ changing T m) (hp : Ledger.Paid T x m) :
    ∃ u, u <+: m ∧ 0 < x i₀ + u.sum i₀ := by
  obtain ⟨ht,v,hv,h⟩ := changes_iff.mp hi
  obtain ⟨u,w,rfl⟩ := List.append_of_mem hv
  have hu : u <+: u ++ v :: w := ⟨_,rfl⟩
  have hv : u ++ [v] <+: u ++ v :: w := ⟨w,by simp⟩
  rcases (hp _ hu _ ht).eq_or_lt with he|he
  · refine ⟨_,hv,(hp _ hv _ ht).lt_of_ne ?_⟩
    rw [List.sum_append,List.sum_singleton,Pi.add_apply,← add_assoc,← he,zero_add]
    exact h.symm
  exact ⟨_,hu,he⟩

theorem sum_high (hd : D ⊆ changing T m) (hm : ∀ v ∈ m, v ∈ V)
    (hp : Ledger.Paid T x m) :
    ∃ k : ℝ, 1 ≤ k ∧ ∃ v ∈ V, ∀ i ∈ D, 0 < k * x i + v i := by
  suffices ∃ k : ℝ, 1 ≤ k ∧ ∃ v ∈ V,
      (∀ i ∈ T, 0 ≤ k * x i + v i) ∧ (∀ i ∈ D, 0 < k * x i + v i) by
    obtain ⟨k,hk,v,hv,_,h⟩ := this
    exact ⟨k,hk,v,hv,h⟩
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨1,le_rfl,0,V.zero_mem,?_,by simp⟩
    exact fun i h => by simpa using hp.start h
  | @insert i D _ ih =>
    obtain ⟨k,hk,v,hv,ht,hD⟩ := ih (fun _ h => hd (Finset.mem_insert_of_mem h))
    have hi := hd (Finset.mem_insert_self i D)
    obtain ⟨u,hu,he⟩ := high_cut hi hp
    have hm' := RankEases.sum_mem (p := u) (K := V) fun w hw => hm w (hu.subset hw)
    refine ⟨k+1,by linarith,v+u.sum,V.add_mem hv hm',?_,?_⟩
    · intro j hj
      rw [Pi.add_apply]
      linarith only [ht j hj,hp _ hu j hj]
    intro j hj
    rw [Pi.add_apply]
    rcases Finset.mem_insert.mp hj with rfl|h
    · linarith only [he,ht _ (changes_iff.mp hi).1]
    linarith only [hD j h,hp _ hu j (changes_iff.mp (hd hj)).1]

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
