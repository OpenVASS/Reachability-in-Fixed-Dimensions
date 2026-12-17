import Statements.LineContacts
import Proofs.Upper.PlanarStock.Theorem
import Proofs.Upper.FreshSigns.Line

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

namespace StockPath

variable {d n l p r s : ℕ} {m : Fin n → Stock d} {a b c f : Fin n → ℝ}
  {J : Finset (Fin d)} {α : Stock d} {i : Fin d} {k : Fin n} {x y t : ℝ}
variable {j u v : Fin n} {H : Space d}

theorem pos_mem (hm : ∀ k, m k ∈ H) (a : Fin n → ℝ) (s : ℕ) : pos m a s ∈ H := by
  unfold pos beforeSum
  apply H.sum_mem
  intro k _
  split
  · exact H.smul_mem _ (hm _)
  exact H.zero_mem

theorem Contact.line (hj : Contact J α m a i j) (hk : Contact J α m a i k)
    (hm : ∀ k, m k ∈ H) :
    chord m a (j.val+1) (k.val+1) ∈ silentSpace H {i} := by
  refine ⟨H.sub_mem (pos_mem hm a _) (pos_mem hm a _),?_⟩
  intro u hu
  obtain rfl := mem_singleton.mp hu
  rw [chord,Pi.sub_apply]
  linarith [hj.2.2.2,hk.2.2.2]

theorem Contact.small (hk : Contact J α m a i k) (hm : ∀ k, m k ∈ H)
    (hd : dimension H ≤ 2) : dimension (silentSpace H {i}) ≤ 1 := by
  have hn : rankOn H {i} ≠ 0 := by
    intro h
    have he : H.map (mask {i}) = ⊥ := Submodule.finrank_eq_zero.mp h
    obtain ⟨t,ht⟩ := hk.2.1
    have hu : mask {i} (m t) ∈ H.map (mask {i}) := ⟨m t,hm t,rfl⟩
    rw [he,Submodule.mem_bot] at hu
    exact ht (mask_zero.mp hu i (mem_singleton_self i))
  have := rank_sum H {i}
  omega

theorem Contact.nonempty (hk : Contact J α m a i k) (hjk : j < k) :
    (active a (j.val+1) (k.val+1)).Nonempty :=
  ⟨k,active_iff.mpr ⟨hjk,Nat.lt_succ_self _,hk.2.2.1⟩⟩

theorem Contact.distinct (hk : Contact J α m a i k) (hjk : j < k) (h : InOrder m a) :
    chord m a (j.val+1) (k.val+1) ≠ 0 := by
  have he := h _ _ _ (Nat.succ_le_succ (Fin.le_def.mp hjk.le)) le_rfl 1 0
    zero_le_one le_rfl le_rfl zero_le_one (.inl ⟨zero_lt_one,hk.nonempty hjk⟩)
  simpa [chord] using he

theorem line_factor {K : Space d} {u v : Stock d} (hd : dimension K ≤ 1)
    (hu : u ∈ K) (hv : v ∈ K) (hn : u ≠ 0) : ∃ t : ℝ, t • u = v := by
  have h₀ : dimension K ≠ 0 := by
    intro he
    rw [Submodule.finrank_eq_zero.mp he,Submodule.mem_bot] at hu
    contradiction
  let b : K := ⟨u,hu⟩
  have hb : b ≠ 0 := fun e => hn (congrArg Subtype.val e)
  obtain ⟨t,ht⟩ := (finrank_eq_one_iff_of_nonzero' b hb).mp
    (show dimension K = 1 by omega) ⟨v,hv⟩
  exact ⟨t,congrArg Subtype.val ht⟩

end StockPath
end VASS.Ordinary.Raw.Terminal
